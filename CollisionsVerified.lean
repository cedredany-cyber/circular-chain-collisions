import Collisions
import Polynomial
import BinaryData
import TrigNormalized
import TrigAngles
import VariableAngle
import NoiseSup

/-!
Verification entry points for the revised manuscript. All bit bounds refer
to the integers themselves, in a fixed dimension. No machine-time claim
is attached to the formal statements.
-/
open SignedWalk.Circle
open SignedWalk.Circle.Radix
#print axioms Physical.polynomial_classification
#print axioms Size.binary_data
#print axioms Trig.actual_length
#print axioms Trig.real_gap
#print axioms Trig.error_zero_iff
#print axioms VariableAngle.near_quarter
#print axioms VariableAngle.variable_gap
#print axioms NoiseSup.supremum
#print axioms NoiseSup.standard

