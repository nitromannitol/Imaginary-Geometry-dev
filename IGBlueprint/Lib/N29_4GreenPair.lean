import IGBlueprint.Lib.N29_4GreenLimit
import IGBlueprint.Lib.N29_4MixedLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Bounds for a raw high bump mean from the deterministic hull and word
bounds and the exact force formula. -/
theorem bounded_raw_high_mean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → HalfPath} {M : ChordMeans Ω} {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ)
    {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {R E r : ℝ} (hR : 0 < R) (hr : 8*R+4*wordRadius w R+2 < r)
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      (X x).track t ⊆ closedBall 0 R ∧ fillH ((X x).track t) ⊆ closedBall 0 R ∧
      V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) ∧ |e x| ≤ E)
    (hread : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      M x t (highBump r (by have := wordRadius_ge w R; linarith)) =
        (X x).forceMean q w b t (V x t) (e x) (r*I)*GFF.bumpMass) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      |M x t (highBump r (by have := wordRadius_ge w R; linarith))| ≤ C := by
  let B := wordRadius w R
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ 6*R).trans (wordRadius_ge w R)
  have hr0 : 0 < r := by linarith
  let φ := highBump r (by linarith)
  let m := GFF.bumpMass
  let K := |(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*(8*R^2+2*B)+|chi q| *(32*R^2)
  let base := b-(Real.sqrt q)⁻¹*(2+tot w .left+tot w .right)*(π/2)
  let C := (K/r+|base|)*|m|
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [hgeom,hread] with x hx hy t ht
  obtain ⟨htrack,hK,hV,he⟩ := hx.2 t ht
  have hL := (edge_bound hx.1 t hR hK htrack .left).trans (wordRadius_ge w R)
  have hR' := (edge_bound hx.1 t hR hK htrack .right).trans (wordRadius_ge w R)
  have h := uniform_force_mean hx.1 t q w b (V x t) (e x) hR hK
    (wordRadius_driver hx.1 t w hR hK htrack hV) hL hR'
    (fun s i => wordRadius_mark hx.1 t hw hR hK htrack s i) he hr
  change |r*((X x).forceMean q w b t (V x t) (e x) (r*I)-base)| ≤ K at h
  rw [abs_mul,abs_of_pos hr0] at h
  have h1 : |(X x).forceMean q w b t (V x t) (e x) (r*I)-base| ≤ K/r :=
    (le_div_iff₀ hr0).2 (by rw [mul_comm]; exact h)
  have h2 : |(X x).forceMean q w b t (V x t) (e x) (r*I)| ≤ K/r+|base| := by
    calc
      |(X x).forceMean q w b t (V x t) (e x) (r*I)| ≤
          |(X x).forceMean q w b t (V x t) (e x) (r*I)-base| +|base| := by
        simpa only [sub_zero] using abs_sub_le ((X x).forceMean q w b t (V x t) (e x) (r*I)) base 0
      _ ≤ _ := add_le_add h1 le_rfl
  rw [hy t ht,abs_mul]
  exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans (le_max_left _ _)

/-- The actual mixed Green martingale at a safe bounded hull stop,
normalized to unit bump mass. The remote height is larger than the
nearer height by the stated deterministic margin. -/
theorem green_stopped_pair_normalized {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {M : ChordMeans Ω}
    (hc : GreenBrackets P F X M) {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ)
    {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (nullAugmented F P) τ) {T : ℝ≥0} (hτT : ∀ x, τ x ≤ T)
    {R E r s : ℝ} (hR : 0 < R) (hs : 8*R+4*wordRadius w R+2 < s)
    (hr : 8*R+4*wordRadius w R+4*s+2 < r)
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      (X x).track t ⊆ closedBall 0 R ∧ fillH ((X x).track t) ⊆ closedBall 0 R ∧
      V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) ∧ |e x| ≤ E)
    (hrread : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      M x t (highBump r (by have := wordRadius_ge w R; linarith)) =
        (X x).forceMean q w b t (V x t) (e x) (r*I)*GFF.bumpMass)
    (hsread : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      M x t (highBump s (by have := wordRadius_ge w R; linarith)) =
        (X x).forceMean q w b t (V x t) (e x) (s*I)*GFF.bumpMass) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Martingale Z (usualAugmentation F P) P ∧ (∀ x, Continuous (Z · x)) ∧
      ∀ᵐ x ∂P, ∀ t, Z t x =
        (X x).forceMean q w b (cutAt τ t x) (V x (cutAt τ t x)) (e x) (r*I)*
        (X x).forceMean q w b (cutAt τ t x) (V x (cutAt τ t x)) (e x) (s*I)-
          actualGreenDiff (X x) (cutAt τ t x) (r*I) (s*I) := by
  have hB := wordRadius_ge w R
  have hs' : 8*R+2 < s := by linarith
  have hr' : 8*R+4*s+2 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  let φ := highBump r (by linarith)
  let ψ := highBump s (by linarith)
  let m := GFF.bumpMass
  have hm0 : m ≠ 0 := GFF.bumpMass_pos.ne'
  let c := greenCov H φ ψ
  obtain ⟨C,hC,hCr⟩ := bounded_raw_high_mean hw b hR (show 8*R+4*wordRadius w R+2 < r by linarith)
    hgeom hrread
  obtain ⟨D,hD,hDs⟩ := bounded_raw_high_mean hw b hR hs hgeom hsread
  let ζ := fun x => (X x).lifetime φ ψ
  have hsafe : ∀ᵐ x ∂P, τ x < ζ x := by
    filter_upwards [hgeom] with x hx
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hτT x))
    have hK := (hx.2 t ht.le).2.1
    have hφ := (GFF.tsupport_bumpFun_subset zero_lt_one).trans
      (highBump_survives hx.1 hR hK (show 8*R+2 < r by linarith) (t := t) le_rfl)
    have hψ := (GFF.tsupport_bumpFun_subset zero_lt_one).trans
      (highBump_survives hx.1 hR hK hs' (t := t) le_rfl)
    rw [←ht]
    exact (survives_iff_lifetime hx.1 φ ψ t).1 ⟨hφ,hψ⟩
  let L := C*D+|c| +m^2*(16*(s+R)/r)
  have hb : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      |M x t φ*M x t ψ+greenCov ((X x).exterior t) φ ψ| ≤ L := by
    filter_upwards [hgeom,hCr,hDs] with x hx hy hz t ht
    have hK := (hx.2 t ht).2.1
    have hrB := highBump_survives hx.1 hR hK (show 8*R+2 < r by linarith) le_rfl
    have hsB := highBump_survives hx.1 hR hK hs' le_rfl
    have hQ := actualGreen_bumps hx.1 t zero_lt_one zero_lt_one hrB hsB
    change c-greenCov ((X x).exterior t) φ ψ = _ at hQ
    simp only [one_pow,one_mul] at hQ
    have hQ' : greenCov ((X x).exterior t) φ ψ = c-m*m*actualGreenDiff (X x) t (r*I) (s*I) := by
      change c-_ = m*m*actualGreenDiff (X x) t (r*I) (s*I) at hQ
      linarith
    have h := uniform_green_mixed hx.1 t hR hK hs' hr'
    rw [abs_mul,abs_of_pos hr0] at h
    have hD' : |actualGreenDiff (X x) t (r*I) (s*I)| ≤ 16*(s+R)/r :=
      (le_div_iff₀ hr0).2 (by rw [mul_comm]; exact h)
    rw [hQ',show M x t φ*M x t ψ+(c-m*m*actualGreenDiff (X x) t (r*I) (s*I)) =
      M x t φ*M x t ψ+c+(-(m^2*actualGreenDiff (X x) t (r*I) (s*I))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg m)]
    refine add_le_add ((abs_add_le _ _).trans ?_) (mul_le_mul_of_nonneg_left hD' (sq_nonneg m))
    rw [abs_mul]
    exact add_le_add (mul_le_mul (hy t ht) (hz t ht) (abs_nonneg _) hC) le_rfl
  obtain ⟨Z,hZ,hZc,hZe⟩ := stopped_martingale_of_green_local (hc.2 φ ψ) hτ hτT hsafe hb
  have hZb : ∀ᵐ x ∂P, ∀ t, |Z t x| ≤ L := by
    filter_upwards [hZe,hb] with x hx hy t
    rw [hx t]
    exact hy (cutAt τ t x) (by rw [coe_cutAt]; exact min_le_right _ _)
  refine ⟨fun t x => (m^2)⁻¹*(Z t x-c),((bounded_martingale_usual hZ hZc hZb).sub
    (martingale_const _ _ _)).smul _,fun x => continuous_const.mul ((hZc x).sub continuous_const),?_⟩
  filter_upwards [hZe,hgeom,hrread,hsread] with x hz hg hMr hMs t
  let u := cutAt τ t x
  have ht : (u : WithTop ℝ≥0) ≤ τ x := by rw [coe_cutAt]; exact min_le_right _ _
  have hK := (hg.2 u ht).2.1
  have hrB := highBump_survives hg.1 hR hK (show 8*R+2 < r by linarith) le_rfl
  have hsB := highBump_survives hg.1 hR hK hs' le_rfl
  have hQ := actualGreen_bumps hg.1 u zero_lt_one zero_lt_one hrB hsB
  change c-greenCov ((X x).exterior u) φ ψ = _ at hQ
  simp only [one_pow,one_mul] at hQ
  have hQ' : greenCov ((X x).exterior u) φ ψ = c-m*m*actualGreenDiff (X x) u (r*I) (s*I) := by
    change c-_ = m*m*actualGreenDiff (X x) u (r*I) (s*I) at hQ
    linarith
  have he : Z t x = M x u φ*M x u ψ+greenCov ((X x).exterior u) φ ψ := hz t
  rw [he,hMr u ht,hMs u ht,hQ']
  change (m^2)⁻¹*(_*m*(_*m)+(c-m*m*actualGreenDiff (X x) u (r*I) (s*I))-c) = _
  field_simp
  ring

end IGBlueprint.Lib.N29_4
