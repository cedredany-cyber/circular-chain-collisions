import CollisionsVerified
import DTreeSimplex
import DTreeFlex
import CostBuild
import CostExec

/-!
Verification entry points. The charge is for a specified model with explicit
indices, a fixed layout and constant table per dimension. It is not a
statement about running the Lean elaborator or searching over orders.
-/
open SignedWalk.Circle.Radix
#print axioms DTree.construction
#print axioms DTree.placementEquiv
#print axioms DTree.simplex
#print axioms DTree.rigidity
#print axioms Serial.decoded_instance
#print axioms Size.Work.launch_correct
#print axioms Size.Work.safeguards
#print axioms Size.Work.build

