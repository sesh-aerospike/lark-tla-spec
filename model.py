#!/usr/bin/env python3

from more_itertools import powerset

ROSTER = ["A", "B", "C", "D", "E"]
RF = 3

print("Roster")
print("{" + ", ".join(ROSTER) + "}")

c = [x for x in powerset(ROSTER) if len(x) >= RF]

print("SuperMajority")

sm_1 = [x for x in c if len(x) > len(ROSTER) - RF]
sm_2 = map(lambda x: "{" + ", ".join(x) + "}", sm_1)

print("{" + ", ".join(sm_2) + "}")

print("AllRosterReplicas")

print("{{" + ", ".join(ROSTER[:RF]) + "}}")

print("SimpleMajority")

reps = set(ROSTER[:RF])

sm_1 = [x for x in c
        if (len(x) > len(ROSTER) // 2
            and len(set(x).intersection(reps)) > 0)]

sm_2 = map(lambda x: "{" + ", ".join(x) + "}", sm_1)

print("{" + ", ".join(sm_2) + "}")

print("HalfRoster")

if len(ROSTER) % 2 == 0:
    hr_1 = [x for x in c
            if (len(x) == len(ROSTER) // 2
                and "A" in x)]
else:
    hr_1 = []

hr_2 = map(lambda x: "{" + ", ".join(x) + "}", hr_1)

print("{" + ", ".join(hr_2) + "}")

print("PickReplicas")

pr = map(lambda x: "{" + ", ".join(x) + "} :> {" + ", ".join(x[:RF]) + "}", c)

print(" @@\n".join(pr))

print("PickDefault")

pl_1 = map(lambda x: x[:RF], c)
pl_2 = []

for x in pl_1:
    if x not in pl_2:
        pl_2.append(x)

pl_3 = map(lambda x: "{" + ", ".join(x) + "} :> " + x[0], pl_2)

print(" @@\n".join(pl_3))
