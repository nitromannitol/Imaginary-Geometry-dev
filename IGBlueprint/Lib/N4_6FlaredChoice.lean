import IGBlueprint.Lib.N4_6FlaredCover
import IGBlueprint.Lib.N4_6FlaredNest

/-! Countably many flared nests suffice for compact receiving continuations,
with the outer base still lying inside the interval of regular reflection. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Complex

namespace IGBlueprint.Lib.N4_6FlaredChoice

open IGBlueprint IGBlueprint.Lib.N4_6Flare IGBlueprint.Lib.N4_6FlaredCover
open IGBlueprint.Lib.N4_6FlaredCap IGBlueprint.Lib.N4_6FlaredNest
open QuantumZipper (Hbar)

/-- A rational inner base contains all the real contacts of a compact set,
with three nested radii staying within the prescribed open real interval. -/
theorem exists_rational_flared_nest {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ Hbar)
    {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    (hbase : ∀ z ∈ K, z.im = 0 → z.re ∈ Ioo l r) :
    ∃ (c m h ρ R S : ℚ) (hm : 0 ≤ (m : ℝ)) (hh : 0 < (h : ℝ)),
      let N := flaredNest (c : ℝ) (m : ℝ) (h : ℝ) (ρ : ℝ) (R : ℝ) (S : ℝ) hm hh
      N.valid ∧ N.outer.flat ⊆ Ioo l r ∧
      K ⊆ flareHomeo (c : ℝ) (m : ℝ) (h : ℝ) hm hh '' (ball (0 : ℂ) (ρ : ℝ) ∩ Hbar) := by
  let J := insert (0 : ℂ) (K ∩ {z : ℂ | z.im = 0})
  have hJ : IsCompact J := (hK.inter_right (isClosed_eq continuous_im continuous_const)).insert _
  have hJn : J.Nonempty := ⟨0,mem_insert _ _⟩
  have hJbase (z : ℂ) (hz : z ∈ J) : z.re ∈ Ioo l r := by
    rcases hz with rfl | hz
    · simpa using And.intro hl hr
    · exact hbase z hz.1 hz.2
  obtain ⟨z₁,hz₁,hmin⟩ := hJ.exists_isMinOn hJn continuous_re.continuousOn
  obtain ⟨z₂,hz₂,hmax⟩ := hJ.exists_isMaxOn hJn continuous_re.continuousOn
  let a := z₁.re
  let b := z₂.re
  have ha : l < a := (hJbase z₁ hz₁).1
  have hb : b < r := (hJbase z₂ hz₂).2
  have ha0 : a ≤ 0 := by simpa [a] using isMinOn_iff.1 hmin (0 : ℂ) (mem_insert _ _)
  have hb0 : 0 ≤ b := by simpa [b] using isMaxOn_iff.1 hmax (0 : ℂ) (mem_insert _ _)
  obtain ⟨p,hpl,hpa⟩ := exists_rat_btwn ha
  obtain ⟨q,hbq,hqr⟩ := exists_rat_btwn hb
  let c : ℚ := (p+q)/2
  let ρ : ℚ := (q-p)/2
  have hc : (c : ℝ) = ((p : ℝ)+(q : ℝ))/2 := by norm_num [c]
  have hρ : (ρ : ℝ) = ((q : ℝ)-(p : ℝ))/2 := by norm_num [ρ]
  have hp0 : (p : ℝ) < 0 := hpa.trans_le ha0
  have hq0 : 0 < (q : ℝ) := hb0.trans_lt hbq
  have hρ0 : 0 < (ρ : ℝ) := by rw [hρ]; linarith
  let T := min ((c : ℝ)-l) (r-(c : ℝ))
  have hρT : (ρ : ℝ) < T := by
    dsimp [T]
    rw [lt_min_iff,hc,hρ]
    constructor <;> linarith
  obtain ⟨R,hρR,hRT⟩ := exists_rat_btwn hρT
  obtain ⟨S,hRS,hST⟩ := exists_rat_btwn hRT
  have hbase' (z : ℂ) (hz : z ∈ K) (hzr : z.im = 0) : |z.re-(c : ℝ)| < (ρ : ℝ) := by
    have hzJ : z ∈ J := Or.inr ⟨hz,hzr⟩
    have h₁ : a ≤ z.re := isMinOn_iff.1 hmin z hzJ
    have h₂ : z.re ≤ b := isMaxOn_iff.1 hmax z hzJ
    rw [hc,hρ,abs_lt]
    constructor <;> linarith
  obtain ⟨m,h,hm,hh,hcover⟩ := exists_flared_cover hK hKH hρ0 hbase'
  let N := flaredNest (c : ℝ) (m : ℝ) (h : ℝ) (ρ : ℝ) (R : ℝ) (S : ℝ) hm hh
  have hn : N.valid := flaredNest_valid hm hh (by rw [hc,hρ]; linarith) (by rw [hc,hρ]; linarith) hρR hRS
  refine ⟨c,m,h,ρ,R,S,hm,hh,hn,?_,hcover⟩
  intro z hz
  change z ∈ Icc ((c : ℝ)-(S : ℝ)) ((c : ℝ)+(S : ℝ)) at hz
  have hS₁ := hST.trans_le (min_le_left ((c : ℝ)-l) (r-(c : ℝ)))
  have hS₂ := hST.trans_le (min_le_right ((c : ℝ)-l) (r-(c : ℝ)))
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

end IGBlueprint.Lib.N4_6FlaredChoice
