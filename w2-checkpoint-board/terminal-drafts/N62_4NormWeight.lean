import IGBlueprint.Lib.N62_4NormEmbedding
import InteractingSLE.Spec.Sec4.PartialSums

set_option autoImplicit false
noncomputable section
open Set Finset
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N7_1N
open InteractingSLE.LP (amXL amClsL amPos amCls amWeight amXL_amClsL amPos_amCls)

/-- All weighted readings at a position are retained under zero-insertion,
including arbitrary geometric images of the original position. -/
theorem seeded_weighted_sums (w : Word) (f : ℝ → ℝ) :
    (∑ i, f ((N6_3.seeded w).xL i)*(N6_3.seeded w).ρL i)=(∑ i,f (w.xL i)*w.ρL i) ∧
    (∑ i, f ((N6_3.seeded w).xR i)*(N6_3.seeded w).ρR i)=(∑ i,f (w.xR i)*w.ρR i) := by
  constructor
  · change (∑ i : Fin (w.left.length+1), f (((0,0)::w.left).get i).1 * (((0,0)::w.left).get i).2) = _
    rw [Fin.sum_univ_succ]
    change f 0 * 0 + (∑ i, f (w.xL i)*w.ρL i) = _
    simp
  · change (∑ i : Fin (w.right.length+1), f (((0,0)::w.right).get i).1 * (((0,0)::w.right).get i).2) = _
    rw [Fin.sum_univ_succ]
    change f 0 * 0 + (∑ i, f (w.xR i)*w.ρR i) = _
    simp

/-- The exact merged finite data preserve weighted reads under every
function of the original force position. -/
theorem normalized_weighted_sums {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered) (f : ℝ→ℝ) :
    (∑ i,f ((fw k w).xL i)*(fw k w).ρL i)=(∑ i,f ((N6_3.seeded w).xL i)*(N6_3.seeded w).ρL i) ∧
    (∑ i,f ((fw k w).xR i)*(fw k w).ρR i)=(∑ i,f ((N6_3.seeded w).xR i)*(N6_3.seeded w).ρR i) := by
  obtain ⟨eL,eR,h1L,h1R,h2L,h2R,h3L,h3R⟩ := norm_embeddings hk hw
  let W := N6_3.seeded w
  let v := fw k w
  exact ⟨sum_emb (amClsL W.xL) (amXL W.xL) W.xL W.ρL (amXL_amClsL W.xL)
    v.xL v.ρL eL h1L h2L h3L f,
    sum_emb (amCls W.xR) (amPos W.xR) W.xR W.ρR (amPos_amCls W.xR)
    v.xR v.ρR eR h1R h2R h3R f⟩

/-- Equality of all weighted position reads yields equality of the actual
left/right boundary heights after any prescribed geometric image of each
original force label. -/
theorem forceBoundaryData_same_sums {k : ℝ} {w v : Word} (fL fR : ℝ → ℝ)
    (hL : ∀ f : ℝ→ℝ,(∑ i,f (w.xL i)*w.ρL i)=(∑ i,f (v.xL i)*v.ρL i))
    (hR : ∀ f : ℝ→ℝ,(∑ i,f (w.xR i)*w.ρR i)=(∑ i,f (v.xR i)*v.ρR i)) :
    forceBoundaryData k w.ρL w.ρR (fL ∘ w.xL) (fR ∘ w.xR)=
      forceBoundaryData k v.ρL v.ρR (fL ∘ v.xL) (fR ∘ v.xR) := by
  classical
  funext y
  by_cases hy : y<0
  · rw [Sec4.forceBoundaryData_of_neg _ _ _ _ hy,Sec4.forceBoundaryData_of_neg _ _ _ _ hy]
    have he := hL (fun x=>if y<fL x then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at he
    rw [Finset.sum_filter,Finset.sum_filter]
    exact congrArg (fun z=>-sleLambda k*(1+z)) he
  · rw [Sec4.forceBoundaryData_of_nonneg _ _ _ _ (not_lt.1 hy),
      Sec4.forceBoundaryData_of_nonneg _ _ _ _ (not_lt.1 hy)]
    have he := hR (fun x=>if fR x≤y then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at he
    rw [Finset.sum_filter,Finset.sum_filter]
    exact congrArg (fun z=>sleLambda k*(1+z)) he

end IGBlueprint.Lib.N62_4
