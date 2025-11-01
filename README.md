### LARK

This is the TLA+ model that goes with the LARK paper. It models LARK for a
single record in a single partition.

This repository is a TLA+ Toolbox project. We use the
[Clarke pre-release](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0)
(version 1.8.0) of the TLA+ Toolbox.

#### Focus

We decided to limit our complexity budget (i.e, the number of interleavings
allowed by the model), such that TLC model checking would take hours rather
than days for meaningful cluster sizes and replication factors on a single
machine with 64 CPUs.

LARK message exchanges between nodes typically consist of a request and a
response. We spent most of our complexity budget on modeling the requests. In
LARK, reordered, lost, and duplicated messages affect requests more severely
than responses.

When a state transition modifies the state according to a received message, the
same transition also modifies the state according to the corresponding
response. In other words, the following three things happen in a single atomic
step: receiving a request, sending a response, and receiving this response. In
our model, network non-determinism only affects when and how often (possibly
never) a request is received and processed after it was submitted to the
network.

For requests RQ1 and RQ2 with responses RS1 and RS2, for example, this results
in the following four atomic actions that can interleave.

* Send RQ1
* Send RQ2
* Receive RQ1 + send RS1 + receive RS1
* Receive RQ2 + send RS2 + receive RS2

The following interleaving, for example, thus isn't explored by the model:

* Send RQ1
* Send RQ2
* Receive RQ1
* Receive RQ2
* Send RS1
* Send RS2
* Receive RS1
* Receive RS2

However, the following more interesting interleaving is explored:

* Send RQ1
* Send RQ2
* Receive RQ2
* Send RS2
* Receive RS2
* Receive RQ1
* Send RS1
* Receive RS1

We validated this trade-off by reproducing known issues in earlier versions of
LARK, all of which were caused by unexpected request interleavings.

#### Results

We successfully ran a TLC model check for 2 client writes with the following
configurations:

* 2 exchanges
  - Replication factor 2 with 3, 4, and 5 nodes
  - Replication factor 3 with 4 and 5 nodes
* 3 exchanges
  - Replication factor 2 with 3 and 4 nodes

The TLA+ Toolbox project contains the corresponding launchers.

The constants for the different launchers were generated with the `model.py`
Python script included in this repository. Change `RF` and `ROSTER` at the top
of the file to represent the replication factor and the nodes in the cluster.

### LARK.tla

In the following, we look at the constants and variables in `LARK.tla`, and
then go through the model's state transitions.

#### Constants

##### Cluster configuration

* `Roster` - the set of all available nodes: `A`, `B`, `C`, etc.
* `SuperMajority` - all subsets of `Roster` that match the _SuperMajority_ PAC.
* `AllRosterReplicas` - all subsets of `Roster` that match the _AllRosterReplicas_ PAC.
* `SimpleMajority` - all subsets of `Roster` that match the _SimpleMajority_ PAC.
* `HalfRoster` - all subsets of `Roster` that match the _HalfRoster_ PAC.
* `PickReplicas` - maps a subset of `Roster` to the replicas of this subset.
* `PickDefault` - maps a set of replicas to their default leader (left-most node).

Note that the cluster size and replication factor are given implicitly:

* The cluster size is the cardinality of `Roster`.
* The replication factor is the cardinality of the replica sets produced by `PickReplicas`.

##### Model checking

* `Exchanges` - the number of exchanges performed in a model check.
* `Writes` - the number of client writes performed in a model check.
* `Numbers` - a bounded set of natural numbers to represent numeric quantities in the model.

##### Derived

* `PACSets` - all subsets of `Roster` that match any of the PACs.

#### Variables

##### System model

* `Cluster` - the state of the cluster, a function that maps a node to its state.
* `Messages` - the network model, accumulates all messages sent by all nodes.

##### Model checking

* `Issued` - the number of client writes already performed. Limited by `Writes`.
* `FullWriteFlag` - used to ensure that `DupResSuccess` is the only possible
  transition after a `FullWrite` transition. Eliminates some redundancy from
  the model.
* `Committed` - the logical clock of the committed value currently represented
  by the cluster state. Linearizability checking verifies that any successful
  write operation reads and updates this value.
* `Transition` - records information about the most recent transition for
  troubleshooting.

#### Types

* `StateType` - the states a leader can be in.
* `ClockType` - the logical clock assigned to a record.
* `ClusterType` - the type of `Cluster`.
* `MessagesType` - the type of `Messages`.

#### Exchange and rebalance

The `Exchange(nodes)` transition "foresees the future." It determines which
cluster configuration to move towards next. It is an atomic model of a process
that happens non-atomically in reality, but whose atomicity has no bearing on
the correctness of LARK. The `nodes` parameter specifies the nodes that make up
the new cluster.

The following conditions apply:

* There haven't been `Exchanges`-many exchanges yet.
* `nodes` matches the PACs.

The effect is to schedule the following modifications on each node in `nodes`:

* New ER and LR
* New cluster members
* New duplicates
* New leader and acting leader

The scheduled new ER takes effect on a node `n` when the node performs a
`Ready(n)` transition. The `Ready` transitions happen non-deterministically
across nodes.

Once all nodes have performed a `Ready` transition, each node `n` of them is
able to perform a `Rebalance(n)` transition. Again, the `Rebalance` transitions
happen non-deterministically across nodes.

The `Rebalance` transition is what makes the remaining scheduled modifications
take effect on each node. All in all, the transition updates the following
parts of a node's state:

* Whether the node is a duplicate (`Duplicate` flag).
* The PR and LR.
* The nodes that constitute the cluster (`NodesInCluster`).
* The set of duplicates in the cluster (`Duplicates`).
* The leader and acting leader.
* Whether the node is full (`Full` flag).

#### Migrations

The `Rebalance` transition also kicks off migrations. It makes all duplicates
migrate into the leader.

* The `Merging` flag is set on the leader and cleared on all other nodes. If
  set on a node, it indicates that this node is currently accepting incoming
  migrations from duplicates.
* The leader expects a migration from each duplicate, the replicas expect
  a migration from the leader (`Migrations`).
* A `mig-req` message is sent by each duplicate. In reality, this isn't atomic.
  However, we consider these interleavings less critical and opted for a faster
  model check.

The `MigReqLeader(l)` transition makes the leader `l` receive and process a
`mig-req` message from a duplicate.

The following conditions apply:

* The leader has the `Merging` flag set, i.e., it needs to be currently
  accepting incoming migrations from duplicates.
* `Migrations` is non-empty, i.e., there must still be outstanding migrations
   from one or more duplicates.
* `mig-req` messages are received in a fixed but unspecified order
  (`CHOOSE x \in Cluster[l].Migrations : TRUE`).
  This removes interleavings that we consider less critical and speeds up model
  checking
* The PR in a `mig-req` message matches the leader's PR.

Each received `mig-req` message has the following effect:

* If the logical clock in the `mig-req` message is more recent than the
  leader's, the leader's logical clock and replication flag (`Replicated`) are
  updated according to the message. This models accepting a more recent version
  of the record from a duplicate.
* In any case, the sender of the message is removed from the set of duplicates
  (`Duplicates`) and the leader does not expect another migration from the
  sender (by removing it from `Migrations`).

The `MigReqLeaderDone(l)` transition happens, when all duplicates are done
migrating into the leader `l`. It kicks off the second part of migrations,
during which the leader migrates out to all replicas.

The following conditions apply:

* The leader still has the `Merging` flag set.
* `Migrations` is empty, i.e., the leader has seen all expected migrations from
  the duplicates.

The transition has the following effect:

* The leader considers itself full (by settings its `Full` flag).
* The leader stops accepting incoming migrations from duplicates (by clearing
  its `Merging` flag).
* The leader sends `mig-req` messages to all replicas.

The `MigReqProle(p)` transition makes a replica `p` receive and process a
`mig-req` message from the leader. Its effect on a duplicate is analogous to
`MigReqLeader`'s on the leader.

The `MigDropDuplicate(d)` transition allows a duplicate `d` that isn't a
replica to stop being a duplicate. It happens when:

* All replicas have rebalanced to the duplicate's PR.
* No replica expects a migration from the leader anymore.

The effect of the transition is that the duplicate clears its `Duplicate` flag.

#### Client writes

Incoming client writes to a leader `l` start with either of two transitions:

* `SubsetWrite(l)`, if `l` isn't full and PR ≠ RR.
* `FullWrite()`, if `l` is full or PR = RR.

In the course of the write, the leader transitions through the following states
in the `State` field of the node state:

* `idle`
* `dup-res`
* `repl-write`

Both transitions are subject to the following conditions:

* There haven't been `Writes`-many client writes (`Issued`) yet.
* The node considers itself the leader or acting leader. This models steps 4
  and 5 in the rebalance process.
  - If the previous leader is retained in step 4, then this corresponds to
    a transition history where only the acting leader takes a client write.
  - If the leader changes in step 5, then this corresponds to a transition
    history where a hand-off happens from the acting leader to the leader,
    and both can take a client write.
* The node is in `idle` state.

The `FullWrite` transition is the simpler of the two, as it does not have to
deal with duplicate resolution. The following conditions apply:

* The node is full or PR = RR.
* The nodes in the cluster match the _SimpleMajority_ or _HalfRoster_
  condition.
* The record is replicated (`Replicated` flag).

`FullWrite` then sets `FullWriteFlag` to directly transition to `DupResSuccess`
without performing any duplicate resolution.

The following conditions apply to the `SubsetWrite` transition:

* The node isn't full and PR ≠ RR.
* The nodes in the cluster match the _SuperMajority_ or _AllRosterReplicas_
  condition.

#### Duplicate resolution

The `SubsetWrite` transition triggers duplicate resolution by updating the
node's state as follows:

* Set the state to `dup-res`.
* Initialize the set of duplicates (`PendingDupRes`), i.e., the set of nodes
  from which to expect a response.

Finally, the transition sends `dup-res-req` messages to all duplicates.

The `DupResReq(d)` transition makes a duplicate `d` receive and process a
`dup-res-req` message. As stated previously, receiving and processing a request
is atomically fused to sending, receiving, and processing the corresponding
response, in order to reduce the number of less interesting interleavings that
are explored in a model check. Consequently, this transition also makes the
leader receive and process the response.

The transition is subject to the following conditions:

* The duplicate believes that the sender of the `dup-res-req` message is in
  its cluster.
* The following are a consequence of the request-response atomicity and,
  in reality, correspond to receiving and processing the response on the
  leader:
  - The leader is in `dup-res` state.
  - The leader still expects a response from this duplicate, i.e., the duplicate
    is in `PendingDupRes`.
  - The leader's message ID counter (`ID`) still matches the ID included in the
    `dup-res-req` message. (The leader only accepts responses with a message ID
    that matches its request's.)

The effect of the transition is:

* If the duplicate holds a version of the record with a logical clock that is
  more recent than the logical clock of the leader's version, then the leader's
  version is overwritten with the duplicate's.
* In any case, the leader removes the duplicate from the set of duplicates it
  expects a response from (`PendingDupRes`).

Error responses from duplicates as well as network timeouts on a leader `l` are
implemented by the `DupResFailure(l)` transition. Its only condition is that
the leader is in `dup-res` state, so that it can "fire" at any time during
duplicate resolution. Its effect is to reset the leader's state to `idle` and
to clear `PendingDupRes`.

The `DupResSuccess(l)` transition happens for a leader `l`, when that leader
has received all responses it expected. It is subject to the following
conditions:

* The leader is in `dup-res` state.
* The set of duplicates from which it expects a response (`PendingDupRes`) is
  empty.
* The leader's version of the record is replicated. Note that the model does
  not re-replicate, as re-replication can be seen as another client write with
  an identical record value. In case duplicate resolution didn't find a
  replicated version of the record in the cluster, the only way out of
  `dup-res` state is via `DupResFailure`.

#### Leader write

`DupResSuccess` also takes care of storing the client-provided new version of
the record on the leader. As explained previously, `FullWrite` piggy-backs on
this via the `FullWriteFlag` flag, even though it doesn't need to perform
duplicate resolution per se.

The new record version is stored by:

* Recording the logical clock of the existing record version (`OldClock`). This
  is used in the correctness invariant to establish linearizability, i.e., that
  any write reads the record version written by the preceding write.
* Updating the logical clock (`Clock`) of the leader's record version. This
  models laying down the client-provided record on the leader.
* Marking the record as unreplicated (by clearing `Replicated`).

#### Replica writes

Lastly, `DupResSuccess` also triggers the leader's replica writes. (Again,
`FullWrite` piggy-backs on this.) To this end, the leader:

* Sends `repl-write-req` messages to all replicas.
* Populates the set of outstanding replica writes (`PendingReplWrite`) with all
  replicas.

Replica writes are modeled similarly to duplicate resolution. In particular,
timeouts and failures share the `ReplWriteFailure(l)` transition, which only
requires the leader `l` to be in `repl-write` state and which sends the leader
back to `idle` state.

The `ReplWriteReq(p)` transition makes a replica `p` receive a leader's replica
write.

The following conditions apply:

* The `AllowedMessageReplWrite` condition needs to hold. It combines the
  `LeaderNotTooOld`, `SameLeaderRegime`, `LeaderInCluster`, `LeaderNotTooNew`,
  and `NodeInReplicaSet` conditions according to Algorithm 3 (Replica-Write
  Algorithm).
* The `repl-write-req` message's logical clock must be more recent than that of
  the record stored on the replica. If this is not the case, then the replica
  write fails, i.e., the only way for it to proceed is via `ReplWriteFailure`.

The received `repl-write-req` message has the following effect:

* Update the logical clock of the replica's version of the record to the
  logical clock from the message. This models laying down the leader-provided
  record on the replica.
* Clear the replica's replication flag (`Replicated`).
* Remove the replica from the leader's set of outstanding replica writes
  (`PendingReplWrite`). This is a consequence of the request-response atomicity
  and, in reality, corresponds to receiving and processing the replica write
  response on the leader.

Once all replica writes have been successfully processed on their respective
replicas, the `ReplWriteSuccess(l)` transition on the leader `l` wraps up
the replica writes.

The following conditions apply:

* The leader is in state `repl-write`.
* The leader's set of outstanding replica writes (`PendingReplWrite`) is empty.

The effect of the transition is:

* Switch the leader back to `idle` state.
* Set the leader's replication flag (`Replicated`) to mark the record as
  replicated on the leader.
* Make the written record value the currently committed value of the overall
  system (by setting `Committed`).

#### Mark replicated

Moreover, the `ReplWriteSuccess` transition sends `mark-repl-req` messages to
all replicas. After that, the `MarkReplReq(p)` transition on a replica `p`
receives and processes the message addressed to `p`.

The sole condition for `MarkReplReq` is that the logical clock of the replica's
record version has not changed since the replica write.

The sole effect of `MarkReplReq` is to set the replication flag on the replica.

#### Linearizability

Once all replica writes are complete for a new record value, we consider the
written value to be the new committed value of the overall system.

The `LinearizableInv` invariant ascertains at this point that the `OldClock`
value corresponds to the previous committed value. This ascertains that each
record write observes the previous version of the record.
