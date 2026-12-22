import IGBlueprint.Lib.N29_12FinTest

/-!
# Node 29.12: the contact rule below the threshold

`ae_conic_fl`: for `ρ < avoid q` a conic line is a strand of the ordinary field at every time
(28.2). `ae_two`: strands of two angles in one plane field obey the contact rule `Con`.
`Rule`: the contact rule between a conic line and all strands; `rule_below` for `ρ < avoid q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
  {F : WPField (sd p.q).r → PlaneRay}

theorem rs_denseList : denseList (⊤ : Window) rs :=
  ⟨subset_univ _, by rw [rs_dense.closure_range]; exact subset_univ _⟩

/-- **A conic line is a strand** below the threshold. -/
theorem ae_conic_fl (h273 : Frozen27_3) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2)
    (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F)
    (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) (hav : p.ρ < avoid p.q) (w : ℂ) (α : ℝ)
    (m : ℤ) : ∀ᵐ H ∂plaw p, ∀ s, Fl hk hG F (α + m * p.r / p.σ) w p H (lf p S H α m) s := by
  have hprob := isProb_plaw hp
  have hSm := (hS α).meas
  have hX : Measurable fun h : PlaneField => (h, S α h) := measurable_id.prodMk hSm
  set P := (plaw p).map fun h : PlaneField => (h, S α h) with hP
  have hPp : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hprob
  have hfst : P.map Prod.fst = plaw p := by
    rw [hP, Measure.map_map measurable_fst hX]; exact Measure.map_id
  have hgr : ∀ᵐ y ∂P, y.2 = S α y.1 := by
    refine ae_graph hSm ?_
    filter_upwards [(hS α).seq, ae_con hp hk.2 hΦ α] with h ⟨j, hj⟩ hn n
    rw [hj]; exact hn.good_seq j n
  have hs1 := raySample_comp (J := P) (X := Prod.fst) measurable_fst hfst (hS α).sample
  have hs2 : RaySample (.plane p.r) p P 0 α Prod.fst Prod.snd := by
    obtain ⟨h1, -, h3⟩ := hs1
    refine ⟨h1, measurable_snd.aemeasurable, ?_⟩
    simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at h3 ⊢
    obtain ⟨e, he, hal⟩ := h3
    refine ⟨e, he, ?_⟩
    filter_upwards [hal, hgr] with y ⟨i, y1, y2⟩ y3
    exact ⟨i, y1, y3.trans y2⟩
  have h1 := (h28 p hp hk.2 hav).1 (.plane p.r) (fits_conic hp) P α hPp hfst hs2 rs rs_denseList
    (ht hk hG fun θ g => Gd hk hG F θ w g)
    (typical_ht hk hG fun θ => ae_gd h273 h27 h28 hk hG hF θ w)
  have h2 := ae_of_ae_map hX.aemeasurable h1
  filter_upwards [h2, (hS α).seq, ae_con hp hk.2 hΦ α] with h x2 ⟨j, hj⟩ hn s
  have hlive : Ray.live (around ⊤ 0) (S α h) s := by
    have : s ∈ N25_6Fin.Alive (around ⊤ 0) (S α h) := by rw [hj, hn.alive]; trivial
    exact this
  rw [lf_eq hn hj]
  exact fl_of_helper hn hj (x2 s hlive m)

/-- Two good angles with the contact rule. -/
structure Two (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
    (β φ : ℝ) (w : ℂ) (g : PlaneField) : Prop where
  fst : Gd hk hG F β w g
  snd : Gd hk hG F φ w g
  rule : ∀ i j s t, ln F β (rs i) g s = ln F φ (rs j) g t →
    Con p.q ((β - φ) * chi p.q) (ln F β (rs i) g) (ln F φ (rs j) g) s t

theorem ae_two (h273 : Frozen27_3) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2)
    (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F) (β φ : ℝ) (w : ℂ) :
    ∀ᵐ g ∂plaw (sd p.q), Two hk hG F β φ w g := by
  have hχ := chi_pos' hk
  have hper : period p.q = 2 * π * chi p.q := rfl
  have h1 : ∀ᵐ g ∂plaw (sd p.q), ∀ i j s t, ln F β (rs i) g s = ln F φ (rs j) g t →
      Con p.q ((β - φ) * chi p.q) (ln F β (rs i) g) (ln F φ (rs j) g) s t := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases ha : Apart β φ
    · filter_upwards [ae_nr h27 h28 hk hF ha (rs i) (rs j)] with g hg s t hst
      refine ⟨fun ⟨n, hn⟩ => absurd ?_ (ha (-n)), fun _ => hg s t hst⟩
      have h2 : (β - φ) * chi p.q = n * (2 * π) * chi p.q := by rw [hn, hper]; ring
      have h3 := mul_right_cancel₀ hχ.ne' h2
      push_cast; linarith
    · unfold Apart at ha
      push Not at ha
      obtain ⟨n, hn⟩ := ha
      obtain rfl : φ = β + n * (2 * π) := by linarith
      filter_upwards [ae_contact h27 h28 hk hG hF β (rs i) (rs j)] with g hg s t hst
      rw [ln_turn hk] at hst ⊢
      exact ⟨fun _ => (hg s t hst).1, fun h => absurd ⟨-n, by rw [hper]; push_cast; ring⟩ h⟩
  filter_upwards [ae_gd h273 h27 h28 hk hG hF β w, ae_gd h273 h27 h28 hk hG hF φ w, h1]
    with g a b c using ⟨a, b, c⟩

theorem Con.germ {k D : ℝ} {x x' y y' : ℝ → ℂ} {s s' t t' : ℝ} (hx : Germ x x' s s')
    (hy : Germ y y' t t') (h : Con k D x' y' s' t') : Con k D x y s t :=
  ⟨fun hD => CR.germ hx hy (h.1 hD), fun hD => NR.germ hx hy (h.2 hD)⟩

/-- Two flow paths of different angles at a common logarithm. -/
theorem con_of_fl {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {β φ : ℝ} {w : ℂ} {U : Window}
    {h : Fld U} (hT : ∀ L : Lab, L.ok U → ∃ g, Two hk hG F β φ w g ∧ Fits p.q p h L g)
    {a u : ℝ → ℂ} {s t : ℝ} (ha : Fl hk hG F β w p h a s) (hu : Fl hk hG F φ w p h u t)
    (he : a s = u t) : Con p.q ((β - φ) * chi p.q) (ex a) (ex u) s t := by
  obtain ⟨L, -, -, -, -, hL, -, -, hx, hlog, -, -, -⟩ := id ha
  obtain ⟨g, hg, hf⟩ := hT L hL
  obtain ⟨i, v, v', -, -, h1, -⟩ := ha.chart hL hg.fst hf hx hlog one_pos
  rw [he] at hx hlog
  obtain ⟨j, q, q', -, -, h2, -⟩ := hu.chart hL hg.snd hf hx hlog one_pos
  refine Con.germ h1 h2 (hg.rule i j v q ?_)
  rw [h1.pos, h2.pos, he]

/-- The contact rule between a conic line and all flow paths of angle `φ`. -/
def Rule (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ)
    (w : ℂ) (S : ℝ → PlaneField → Ray) (H : PlaneField) (α : ℝ) (m : ℤ) : Prop :=
  ∀ (u : ℝ → ℂ) (t : ℝ), Fl hk hG F φ w p H u t → ∀ s, lf p S H α m s = u t →
    Con p.q (α * p.σ + m * p.r - φ * p.σ) (ex (lf p S H α m)) (ex u) s t

theorem rule_below (h273 : Frozen27_3) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2)
    (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F)
    (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) (hav : p.ρ < avoid p.q) (φ : ℝ) (w : ℂ)
    (α : ℝ) (m : ℤ) : ∀ᵐ H ∂plaw p, Rule hk hG F φ w S H α m := by
  filter_upwards [ae_conic_fl h273 h27 h28 hp hk hG hF hΦ hS hav w α m,
    ae_lift hk hp (fits_conic hp) (ae_two h273 h27 h28 hk hG hF (α + m * p.r / p.σ) φ w)]
    with H h1 h2 u t hu s hs
  have h3 := con_of_fl h2 (h1 s) hu hs
  have hσ := (σ_pos hp hk.2).ne'
  have e : (α + m * p.r / p.σ - φ) * chi p.q = α * p.σ + m * p.r - φ * p.σ := by
    show (α + m * p.r / p.σ - φ) * p.σ = _
    field_simp
  rwa [e] at h3

end IGBlueprint.Lib.N29_12Fin
