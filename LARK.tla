---- MODULE LARK ----

EXTENDS
    Naturals, Sequences, TLC

CONSTANTS
    Roster,
    SuperMajority,
    AllRosterReplicas,
    SimpleMajority,
    HalfRoster,
    PickReplicas,
    PickDefault,
    Exchanges,
    Writes,
    Numbers

VARIABLES
    Cluster,
    Messages,
    Issued,
    FullWriteFlag,
    Committed,
    Transition


(**** Derived constants ****)

PACSets ==
    SuperMajority \union
    AllRosterReplicas \union
    SimpleMajority \union
    HalfRoster


(**** Types ****)

StateType == {
    "idle",
    "dup-res",
    "repl-write"
}

ClockType == [
    RR : Numbers,
    Version : Numbers
]

ClusterType == [
    Roster -> [
        Version : Numbers,
        Exchange : [
            AgreedER : Numbers,
            ActiveER : Numbers,
            LR : Numbers,
            ClusterMembers : SUBSET Roster,
            Duplicates : SUBSET Roster,
            Leader : Roster,
            ActingLeader : Roster
        ],
        Partition : [
            Duplicate : BOOLEAN,
            PR : Numbers,
            LR : Numbers,
            NodesInCluster : SUBSET Roster,
            Duplicates : SUBSET Roster,
            Leader : Roster,
            ActingLeader : Roster,
            Full : BOOLEAN
        ],
        Merging : BOOLEAN,
        Migrations : SUBSET Roster,
        State : StateType,
        Reservation : [
            PR : Numbers,
            Proles : SUBSET Roster
        ],
        ID : Numbers,
        Record : [
            Clock : ClockType,
            OldClock : ClockType,
            Replicated : BOOLEAN
        ],
        PendingDupRes : SUBSET Roster,
        PendingReplWrite : SUBSET Roster
    ]
]

MessageType == UNION {
    [
        From : Roster, To : Roster, Type : {"dup-res-req"},
        PR : Numbers,
        ID : Numbers
    ],
    [
        From : Roster, To : Roster, Type : {"repl-write-req"},
        PR : Numbers,
        LR : Numbers,
        ID : Numbers,
        Clock : ClockType
    ],
    [
        From : Roster, To : Roster, Type : {"mark-repl-req"},
        Clock : ClockType
    ],
    [
        From : Roster, To : Roster, Type : {"mig-req"},
        PR : Numbers,
        Clock : ClockType,
        Replicated : BOOLEAN
    ]
}

TypeOK ==
    /\ Cluster \in ClusterType
    /\ Messages \subseteq MessageType
    /\ FullWriteFlag \in BOOLEAN
    /\ Issued \in Numbers
    /\ Committed \in ClockType


(**** Initialization ****)

TransitionInit == Transition = "Init"

EmptyReservation == [
    PR |-> 0,
    Proles |-> {}
]

EmptyClock == [
    RR |-> 0,
    Version |-> 0
]

ClusterInit ==
    LET
        nodes == Roster
        replicas == PickReplicas[nodes]
        leader == PickDefault[replicas]
    IN
        Cluster = [
            n \in Roster |-> [
                Version |-> 0,
                Exchange |-> [
                    AgreedER |-> 0,
                    ActiveER |-> 0,
                    LR |-> 0,
                    ClusterMembers |-> nodes,
                    Duplicates |-> {},
                    Leader |-> leader,
                    ActingLeader |-> leader
                ],
                Partition |-> [
                    Duplicate |-> n \in replicas,
                    PR |-> 0,
                    LR |-> 0,
                    NodesInCluster |-> nodes,
                    Duplicates |-> {},
                    Leader |-> leader,
                    ActingLeader |-> leader,
                    Full |-> n \in replicas
                ],
                Merging |-> FALSE,
                Migrations |-> {},
                State |-> "idle",
                Reservation |-> EmptyReservation,
                ID |-> 0,
                Record |-> [
                    Clock |-> EmptyClock,
                    OldClock |-> EmptyClock,
                    Replicated |-> TRUE
                ],
                PendingDupRes |-> {},
                PendingReplWrite |-> {}
            ]
]

MessagesInit == Messages = {}

FullWriteFlagInit == FullWriteFlag = FALSE

IssuedInit == Issued = 0

CommittedInit == Committed = EmptyClock

Init ==
    /\ TransitionInit
    /\ ClusterInit
    /\ MessagesInit
    /\ FullWriteFlagInit
    /\ IssuedInit
    /\ CommittedInit


(**** Helpers ****)

Max(s) == CHOOSE x \in s : \A y \in s : x >= y

BetterClock(v1, v2) ==
    \/ v1.RR > v2.RR
    \/ v1.RR = v2.RR /\ v1.Version > v2.Version

AllowedMessageDupRes(msg, d) ==
    LET
        nodes == Cluster[d].Partition.NodesInCluster
    IN
        msg.From \in nodes

AllowedMessageReplWrite(msg, p) ==
    LET
        nodes == Cluster[p].Partition.NodesInCluster
        replicas == PickReplicas[nodes]
        exchange == Cluster[p].Exchange.ActiveER
        partition == Cluster[p].Partition.PR
        leader == Cluster[p].Partition.LR
    IN
        /\ \/ msg.PR + 1 >= exchange    (* LeaderNotTooOld *)
           \/ msg.LR = leader           (* SameLeaderRegime *)
        /\ msg.From \in nodes           (* LeaderInCluster *)
        /\ partition + 1 >= exchange    (* LeaderNotTooNew *)
        /\ msg.To \in replicas          (* NodeInReplicaSet *)


(**** Rebalance ****)

Exchange(nodes) ==
    LET
        max == Max({Cluster[n].Exchange.AgreedER : n \in nodes})
        full == \E n \in nodes :
            /\ Cluster[n].Partition.PR = max
            /\ Cluster[n].Partition.Full
        replicas == PickReplicas[nodes]
        leader == PickDefault[replicas]
    IN
        /\ ~ FullWriteFlag
        /\ max < Exchanges
        /\ \/ nodes \in SuperMajority
           \/ nodes \in AllRosterReplicas
           \/ nodes \in SimpleMajority /\ full
           \/ nodes \in HalfRoster /\ full
        /\ \E acting \in nodes :
            /\ \/ acting = leader
               \/ Cluster[acting].Partition.Duplicate (* allow a duplicate to be acting leader *)
            /\ Cluster' =
                LET
                    same ==
                        /\ Cluster[leader].Partition.PR = max
                        /\ Cluster[leader].Partition.Leader = leader
                        /\ Cluster[acting].Partition.PR = max
                        /\ Cluster[acting].Partition.ActingLeader = acting
                IN
                    [n \in Roster |->
                        IF n \notin nodes THEN
                            Cluster[n]
                        ELSE [
                            Cluster[n] EXCEPT
                                !.Exchange.AgreedER = max + 1,
                                !.Exchange.LR = IF same THEN @ ELSE max + 1,
                                !.Exchange.ClusterMembers = nodes,
                                !.Exchange.Duplicates = {na \in nodes : Cluster[na].Partition.Duplicate},
                                !.Exchange.Leader = leader,
                                !.Exchange.ActingLeader = acting
                    ]
                ]
        /\ Transition' = "Exchange " \o ToString(nodes)
        /\ UNCHANGED <<Messages, FullWriteFlag, Issued, Committed>>

Ready(n) ==
    /\ ~ FullWriteFlag
    /\ Cluster[n].Exchange.ActiveER < Cluster[n].Exchange.AgreedER
    /\ Cluster' =
        [Cluster EXCEPT
            ![n].Exchange.ActiveER = Cluster[n].Exchange.AgreedER
        ]
    /\ Transition' = "Ready " \o ToString(n)
    /\ UNCHANGED <<Messages, FullWriteFlag, Issued, Committed>>

Rebalance(n) ==
    LET
        nodes == Cluster[n].Exchange.ClusterMembers
        replicas == PickReplicas[nodes]
        leader == Cluster[n].Exchange.Leader
        duplicates == Cluster[n].Exchange.Duplicates \ {leader}
        acting == Cluster[n].Exchange.ActingLeader
    IN
        /\ ~ FullWriteFlag
        /\ Cluster[n].Exchange.ActiveER = Cluster[n].Exchange.AgreedER
        /\ Cluster[n].Partition.PR < Cluster[n].Exchange.ActiveER
        /\ \A na \in nodes :
            /\ Cluster[na].Exchange.ActiveER = Cluster[n].Exchange.ActiveER
            /\ Cluster[na].Exchange.AgreedER = Cluster[n].Exchange.AgreedER
        /\ Cluster' =
            [Cluster EXCEPT
                (* final leader's version > other nodes' versions - simluates even regimes *)
                ![n].Version = IF n = leader THEN Writes ELSE 0,
                ![n].Partition.Duplicate = @ \/ n \in replicas,
                ![n].Partition.PR = Cluster[n].Exchange.ActiveER,
                ![n].Partition.LR = Cluster[n].Exchange.LR,
                ![n].Partition.NodesInCluster = nodes,
                ![n].Partition.Duplicates = duplicates,
                ![n].Partition.Leader = leader,
                ![n].Partition.ActingLeader = acting,
                ![n].Partition.Full =
                    /\ @
                    /\ Cluster[n].Partition.PR + 1 = Cluster[n].Exchange.ActiveER
                    /\ n \in replicas,
                ![n].Merging = (n = leader),
                ![n].Migrations =
                    IF n \in replicas THEN
                        IF n = leader THEN
                            duplicates
                        ELSE
                            {leader}
                    ELSE
                        {}
            ]
        /\ Messages' =
            IF n \in duplicates THEN
                Messages \union {[
                    From |-> n,
                    To |-> leader,
                    Type |-> "mig-req",
                    PR |-> Cluster[n].Exchange.ActiveER, (* partition regime not yet updated *)
                    Clock |-> Cluster[n].Record.Clock,
                    Replicated |-> Cluster[n].Record.Replicated
                ]}
            ELSE
                Messages
        /\ Transition' = "Rebalance " \o ToString(n)
        /\ UNCHANGED <<FullWriteFlag, Issued, Committed>>


(**** Migrations ****)

MigReqLeader(l) ==
    LET
        nodes == Cluster[l].Partition.NodesInCluster
        replicas == PickReplicas[nodes]
        leader == Cluster[l].Partition.Leader
    IN
        /\ ~ FullWriteFlag
        /\ Cluster[l].Merging
        /\ Cluster[l].Migrations /= {}
        /\ \E msg \in Messages :
            /\ msg.From = CHOOSE x \in Cluster[l].Migrations : TRUE
            /\ msg.To = l
            /\ msg.Type = "mig-req"
            /\ msg.PR = Cluster[l].Partition.PR
            /\
                IF BetterClock(msg.Clock, Cluster[l].Record.Clock) THEN
                    Cluster' = [
                        Cluster EXCEPT
                            ![l].Partition.Duplicates = @ \ {msg.From},
                            ![l].Record.Clock = msg.Clock,
                            ![l].Record.Replicated = msg.Replicated,
                            ![l].Migrations = @ \ {msg.From}
                    ]
                ELSE
                    Cluster' = [
                        Cluster EXCEPT
                            ![l].Partition.Duplicates = @ \ {msg.From},
                            ![l].Migrations = @ \ {msg.From}
                    ]
            /\ Transition' = "MigReqLeader " \o ToString(l) \o " <- " \o ToString(msg.From)
            /\ UNCHANGED <<Messages, FullWriteFlag, Issued, Committed>>

MigLeaderDone(l) ==
    LET
        nodes == Cluster[l].Partition.NodesInCluster
        replicas == PickReplicas[nodes]
        leader == Cluster[l].Partition.Leader
        proles == replicas \ {leader}
    IN
        /\ ~ FullWriteFlag
        /\ Cluster[l].Merging
        /\ Cluster[l].Migrations = {}
        /\ Cluster' =
            [Cluster EXCEPT
                ![l].Partition.Full = TRUE,
                ![l].Merging = FALSE
            ]
        /\ Messages' = Messages \union
            {[
                From |-> l,
                To |-> p,
                Type |-> "mig-req",
                PR |-> Cluster[l].Partition.PR,
                Clock |-> Cluster[l].Record.Clock,
                Replicated |-> Cluster[l].Record.Replicated
            ] : p \in proles}
        /\ Transition' = "MigReqLeaderDone " \o ToString(l)
        /\ UNCHANGED <<FullWriteFlag, Issued, Committed>>

MigReqProle(p) ==
    LET
        nodes == Cluster[p].Partition.NodesInCluster
        replicas == PickReplicas[nodes]
        leader == Cluster[p].Partition.leader
        proles == replicas \ {leader}
    IN
        /\ ~ FullWriteFlag
        /\ ~ Cluster[p].Merging (* ensure that p is a prole to not overlap with MigReqLeader *)
        /\ \E msg \in Messages :
            /\ msg.From \in Cluster[p].Migrations
            /\ msg.To = p
            /\ msg.Type = "mig-req"
            /\ msg.PR = Cluster[p].Partition.PR
            /\
                IF BetterClock(msg.Clock, Cluster[p].Record.Clock) THEN
                    Cluster' = [
                        Cluster EXCEPT
                            ![p].Partition.Full = TRUE,
                            ![p].Record.Clock = msg.Clock,
                            ![p].Record.Replicated = msg.Replicated,
                            ![p].Migrations = @ \ {msg.From}
                    ]
                ELSE
                    Cluster' = [
                        Cluster EXCEPT
                            ![p].Partition.Full = TRUE,
                            ![p].Migrations = @ \ {msg.From}
                    ]
            /\ Transition' = "MigReqProle " \o ToString(p) \o " <- " \o ToString(msg.From)
            /\ UNCHANGED <<Messages, FullWriteFlag, Issued, Committed>>

MigDropDuplicate(d) ==
    LET
        nodes == Cluster[d].Partition.NodesInCluster
        replicas == PickReplicas[nodes]
        leader == Cluster[d].Partition.Leader
        proles == replicas \ {leader}
    IN
        /\ ~ FullWriteFlag
        /\ d \notin replicas
        (* Overly strict condition. *)
        /\ \A n \in proles :
            /\ Cluster[n].Partition.PR = Cluster[d].Partition.PR
            /\ Cluster[n].Migrations = {}
        /\ Cluster' =
            [Cluster EXCEPT
                ![d].Partition.Duplicate = FALSE
            ]
        /\ Transition' = "MigDropDuplicate " \o ToString(d)
        /\ UNCHANGED <<Messages, FullWriteFlag, Issued, Committed>>


(**** Client writes ****)

SubsetWrite(l) ==
    LET
        nodes == Cluster[l].Partition.NodesInCluster
        duplicates == Cluster[l].Partition.Duplicates
        acting == Cluster[l].Partition.ActingLeader
        replicas == PickReplicas[nodes]
        leader == Cluster[l].Partition.Leader
    IN
        /\ ~ FullWriteFlag
        /\ Issued < Writes
        (* more generous than necessary - allows acting leader to compete with final leader *)
        /\ \/ l = leader
           \/ l = acting
        /\ \/ nodes \in SuperMajority
           \/ nodes \in AllRosterReplicas
        /\ ~ Cluster[l].Partition.Full
        /\ Cluster[l].Partition.PR /= Cluster[l].Record.Clock.RR
        /\ Cluster[l].State = "idle"
        /\ Cluster' =
            [Cluster EXCEPT
                ![l].State = "dup-res",
                ![l].Reservation.PR = Cluster[l].Partition.PR,
                ![l].ID = @ + 1,
                ![l].PendingDupRes =
                    IF l = leader THEN
                        duplicates (* final leader dup-res does not include self *)
                    ELSE
                        duplicates \union {leader} (* acting leader dup-res includes final leader *)
            ]
        /\ Messages' = Messages \union
            {[
                From |-> l,
                To |-> p,
                Type |-> "dup-res-req",
                PR |-> Cluster[l].Partition.PR,
                ID |-> Cluster[l].ID + 1
            ] : p \in duplicates}
        /\ FullWriteFlag' = (duplicates = {})
        /\ Issued' = Issued + 1
        /\ Transition' = "SubsetWrite " \o ToString(l)
        /\ UNCHANGED <<Committed>>

FullWrite(l) ==
    LET
        nodes == Cluster[l].Partition.NodesInCluster
        acting == Cluster[l].Partition.ActingLeader
        replicas == PickReplicas[nodes]
        leader == Cluster[l].Partition.Leader
    IN
        /\ ~ FullWriteFlag
        /\ Issued < Writes
        (* more generous than necessary - allows acting leader to compete with final leader *)
        /\ \/ l = leader
           \/ l = acting
        /\ \/ nodes \in SimpleMajority
           \/ nodes \in HalfRoster
        /\ \/ Cluster[l].Partition.Full
           \/ Cluster[l].Partition.PR = Cluster[l].Record.Clock.RR
        /\ Cluster[l].State = "idle"
        /\ Cluster[l].Record.Replicated
        /\ Cluster' =
            [Cluster EXCEPT
                ![l].State = "dup-res",
                ![l].Reservation.PR = Cluster[l].Partition.PR,
                ![l].ID = @ + 1
            ]
        /\ FullWriteFlag' = TRUE
        /\ Issued' = Issued + 1
        /\ Transition' = "FullWrite " \o ToString(l)
        /\ UNCHANGED <<Messages, Committed>>


(**** Duplicate resolution ****)

DupResReq(d) ==
    /\ ~ FullWriteFlag
    /\ \E msg \in Messages :
        /\ msg.To = d
        /\ msg.Type = "dup-res-req"
        /\ AllowedMessageDupRes(msg, d)
        /\
            LET
                l == msg.From
            IN
                /\ Cluster[l].State = "dup-res"
                /\ Cluster[l].ID = msg.ID
                /\ d \in Cluster[l].PendingDupRes
                /\
                    IF BetterClock(Cluster[d].Record.Clock, Cluster[l].Record.Clock) THEN
                        Cluster' = [
                            Cluster EXCEPT
                                ![l].Record.Clock = Cluster[d].Record.Clock,
                                ![l].Record.Replicated = Cluster[d].Record.Replicated,
                                ![l].PendingDupRes = @ \ {d}
                        ]
                    ELSE
                        Cluster' = [
                            Cluster EXCEPT
                                ![l].PendingDupRes = @ \ {d}
                        ]
        /\ Transition' = "DupResReq " \o ToString(d) \o " <- " \o ToString(msg.From)
        /\ UNCHANGED <<Messages, FullWriteFlag, Issued, Committed>>

DupResFailure(l) ==
    /\ Cluster[l].State = "dup-res"
    /\ Cluster' =
        [Cluster EXCEPT
            ![l].State = "idle",
            ![l].Reservation = EmptyReservation,
            ![l].PendingDupRes = {}
       ]
    /\ FullWriteFlag' = FALSE
    /\ Transition' = "DupResFailure " \o ToString(l)
    /\ UNCHANGED <<Messages, Issued, Committed>>

DupResSuccess(l) ==
    LET
        nodes == Cluster[l].Partition.NodesInCluster (* based on partition regime, not reservation regime *)
        replicas == PickReplicas[nodes]
        proles == replicas \ {l} (* exclude self, not leader *)
        clock == [
            RR |-> Cluster[l].Reservation.PR,
            Version |-> Cluster[l].Version + 1
        ]
    IN
        /\ Cluster[l].State = "dup-res"
        /\ Cluster[l].PendingDupRes = {}
        /\ Cluster[l].Record.Replicated
        /\ Cluster' =
            [Cluster EXCEPT
                ![l].State = "repl-write",
                ![l].Version = @ + 1,
                ![l].Reservation.Proles = proles,
                ![l].Record.Clock = clock,
                ![l].Record.OldClock = Cluster[l].Record.Clock,
                ![l].Record.Replicated = FALSE,
                ![l].PendingReplWrite = proles
            ]
        /\ Messages' = Messages \union
            {[
                From |-> l,
                To |-> p,
                Type |-> "repl-write-req",
                PR |-> Cluster[l].Reservation.PR,
                LR |-> Cluster[l].Partition.LR,
                ID |-> Cluster[l].ID,
                Clock |-> clock
            ] : p \in proles}
        /\ FullWriteFlag' = FALSE
        /\ Transition' = "DupResSuccess " \o ToString(l)
        /\ UNCHANGED <<Issued, Committed>>


(**** Replica writes ****)

ReplWriteReq(p) ==
    /\ ~ FullWriteFlag
    /\ \E msg \in Messages :
        /\ msg.To = p
        /\ msg.Type = "repl-write-req"
        /\ AllowedMessageReplWrite(msg, p)
        /\ BetterClock(msg.Clock, Cluster[p].Record.Clock)
        /\ Cluster' =
            LET
                l == msg.From
            IN
                [Cluster EXCEPT
                    ![p].Record.Clock = msg.Clock,
                    ![p].Record.Replicated = FALSE,
                    ![l].PendingReplWrite =
                        IF
                            /\ Cluster[l].State = "repl-write"
                            /\ Cluster[l].ID = msg.ID
                            /\ p \in Cluster[l].PendingReplWrite
                        THEN
                            @ \ {p}
                        ELSE
                            @
                ]
        /\ Transition' = "ReplWriteReq " \o ToString(p) \o " <- " \o ToString(msg.From)
        /\ UNCHANGED <<Messages, FullWriteFlag, Issued, Committed>>

ReplWriteFailure(l) ==
    /\ ~ FullWriteFlag
    /\ Cluster[l].State = "repl-write"
    /\ Cluster' =
        [Cluster EXCEPT
            ![l].State = "idle",
            ![l].Reservation = EmptyReservation,
            ![l].Record.OldClock = EmptyClock,
            ![l].PendingReplWrite = {}
        ]
    /\ Transition' = "ReplWriteFailure " \o ToString(l)
    /\ UNCHANGED <<Messages, FullWriteFlag, Issued, Committed>>

ReplWriteSuccess(l) ==
    /\ ~ FullWriteFlag
    /\ Cluster[l].State = "repl-write"
    /\ Cluster[l].PendingReplWrite = {}
    /\ Cluster' =
        [Cluster EXCEPT
            ![l].State = "idle",
            ![l].Reservation = EmptyReservation,
            ![l].Record.OldClock = EmptyClock,
            ![l].Record.Replicated = TRUE
        ]
    /\ Messages' = Messages \union
        {[
            From |-> l,
            To |-> p,
            Type |-> "mark-repl-req",
            Clock |-> Cluster[l].Record.Clock
        ] : p \in Cluster[l].Reservation.Proles}
    /\ Committed' = Cluster[l].Record.Clock
    /\ Transition' = "ReplWriteSuccess " \o ToString(l)
    /\ UNCHANGED <<FullWriteFlag, Issued>>


(**** Mark replicated ****)

MarkReplReq(p) ==
    /\ ~ FullWriteFlag
    /\ \E msg \in Messages :
        /\ msg.To = p
        /\ msg.Type = "mark-repl-req"
        /\ msg.Clock = Cluster[p].Record.Clock
        /\ Cluster' =
            [Cluster EXCEPT
                ![p].Record.Replicated = TRUE
            ]
        /\ Transition' = "MarkReplReq " \o ToString(p) \o " <- " \o ToString(msg.From)
        /\ UNCHANGED <<Messages, FullWriteFlag, Issued, Committed>>


(**** Transitions ****)

Next ==
    \/ \E ns \in PACSets : Exchange(ns)
    \/ \E n \in Roster   : Ready(n)
    \/ \E n \in Roster   : Rebalance(n)
    \/ \E l \in Roster   : MigReqLeader(l)
    \/ \E l \in Roster   : MigLeaderDone(l)
    \/ \E p \in Roster   : MigReqProle(p)
    \/ \E d \in Roster   : MigDropDuplicate(d)
    \/ \E l \in Roster   : SubsetWrite(l)
    \/ \E l \in Roster   : FullWrite(l)
    \/ \E d \in Roster   : DupResReq(d)
    \/ \E l \in Roster   : DupResFailure(l)
    \/ \E l \in Roster   : DupResSuccess(l)
    \/ \E p \in Roster   : ReplWriteReq(p)
    \/ \E l \in Roster   : ReplWriteFailure(l)
    \/ \E l \in Roster   : ReplWriteSuccess(l)
    \/ \E p \in Roster   : MarkReplReq(p)


(**** Testing ****)

LinearizableInv ==
    \A n \in Roster :
    /\ Cluster[n].State = "repl-write"
    /\ Cluster[n].PendingReplWrite = {}
    =>
    /\ Cluster[n].Record.OldClock = Committed

TestOK ==
    /\ LinearizableInv

====
