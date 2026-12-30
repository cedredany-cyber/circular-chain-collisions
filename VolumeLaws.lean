import RealSets
import CoordinatesFinite
import LebesgueBase
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Hull
namespace Measure

open SignedWalk.Euclid
def content (k : ℕ) (S : Shape) := vol (spatialSet k S)
variable {k : ℕ} {S : Shape} {M : ℕ → Vec}

theorem finite_pieces (Q : ℝ) (h : Pieces (poleSet k M) S) :
    IsCompact (spatialSet k (scale Q S)) := by
  induction h with
  | one p q =>
    rw [scaled_simplex,simplex_image]
    exact compact_image _ _
  | more _ _ ha hb =>
    rw [scaled_union]
    exact ha.union hb

theorem lebesgue {Q : ℝ} (pos : 0 < Q) (hm : cut k M) :
    Laws Q k M (content k) where
  mono _ _ h sub := lower_mono (spatial_mono sub) (finite_pieces Q h)
  add S T hs ht thinST := by
    obtain ⟨a,b,nz,h⟩ := inter_thin pos hm hs ht thinST
    unfold content
    rw [scaled_union]
    exact glue (finite_pieces Q hs) (finite_pieces Q ht) a b nz h
  simplex p q := by
    unfold content
    rw [scaled_simplex,simplex_image,fac_factorial,← det_matrix]
    exact simplex_volume _ _

theorem laws {Q : ℝ} (pos : 0 < Q) (k : ℕ) :
    Laws Q k (actual pole k) (content k) :=
  lebesgue pos (fun i hi => actual_supported k pole _ ⟨i,hi,rfl⟩)

#print axioms finite_pieces
#print axioms lebesgue
#print axioms laws

end Measure

end
end SignedWalk.Circle.Radix
