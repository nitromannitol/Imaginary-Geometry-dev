import IGBlueprint.Lib.N52_1FinFine
import IGBlueprint.Lib.N52_1FinBoxA
import IGBlueprint.Lib.N40_3FinRetDefs

/-!
# Node 40.3: common points near a contact

`Bd d x y s t`: at the contact `x s = y t` the second path crosses the first one, or near it the common points have dimension at
most `d`. `Bd.germ`: this is a property of the two germs. `bd_of_box`: it follows from the contact rule and a small gate pair
(node 52.1), where `d` is the dimension for the height difference of the two paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N52_1Fin (Box BoxRule Rail fineTest lp_range)

variable {x x' y y' : ℝ → ℂ} {s s' t t' d k : ℝ}

/-- Near the times `s`, `t` the common points have dimension at most `d`. -/
def LD (d : ℝ) (x y : ℝ → ℂ) (s t : ℝ) : Prop := ∃ I ∈ 𝓝 s, ∃ J ∈ 𝓝 t, dimH (x '' I ∩ y '' J) ≤ ENNReal.ofReal d

/-- A crossing, or few common points. -/
def Bd (d : ℝ) (x y : ℝ → ℂ) (s t : ℝ) : Prop :=
  (∃ (e : Side) (f : Flattening), f.straight (pass x) s ∧ f.switched e (pass y) t) ∨ LD d x y s t

theorem germ_nhds (h : Germ x x' s s') {I : Set ℝ} (hI : I ∈ 𝓝 s') : ∃ I' ∈ 𝓝 s, x '' I' ⊆ x' '' I := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := h
  have hJ : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hc := hσ.cont.continuousAt hJ
  refine ⟨σ ⁻¹' I ∩ Icc (s - ε) (s + ε), inter_mem (hc (by rwa [h0])) hJ, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨σ r, hr.1, hσ.pos r hr.2⟩

theorem Bd.germ (hx : Germ x x' s s') (hy : Germ y y' t t') (h : Bd d x' y' s' t') : Bd d x y s t := by
  rcases h with ⟨e, f, hf, hsw⟩ | ⟨I, hI, J, hJ, h⟩
  · exact Or.inl ⟨e, f, Germ.straight hx hf, switched_germ (Germ.symm hy) hsw⟩
  · obtain ⟨I', hI', h1⟩ := germ_nhds hx hI
    obtain ⟨J', hJ', h2⟩ := germ_nhds hy hJ
    exact Or.inr ⟨I', hI', J', hJ', (dimH_mono (inter_subset_inter h1 h2)).trans h⟩

theorem rail_arc {C : GateChart} {a v : Passage} {τ : ℝ → ℝ} {s₀ s₁ r : ℝ} (h : Rail C a v τ s₀ s₁)
    (hr : r ∈ Ioo s₀ s₁) : v.gateArc (τ r) := by
  have h1 : 0 < τ r := h.zero ▸ h.mono (left_mem_Icc.2 h.lt.le) (Ioo_subset_Icc_self hr) hr.1
  have h2 : τ r < τ s₁ := h.mono (Ioo_subset_Icc_self hr) (right_mem_Icc.2 h.lt.le) hr.2
  obtain ⟨-, g2, g3, g4⟩ := h.gate
  exact ⟨h1, h2.trans g2, g3.mono (Icc_subset_Icc le_rfl h2.le), g4.mono_left (Ioc_subset_Ioc le_rfl h2.le)⟩

/-- **The common points in a small gate pair.** -/
theorem ld_of_box {T : GatePair → Set HField} (hT : ∀ g, T g ⊆ fineTest k g) {a b : Passage} {e : Side} {δ : ℝ}
    (h : Box k T a b s t e δ) (hk : flowing k) (hr : a.rule b k s t) {D : ℝ} (hD : b.offset - a.offset = D)
    (hD1 : |D| ≤ π * chi k) : LD (gd k |D|) a.pos b.pos s t := by
  obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, hg, hH, -, hC, -, h1, h2, -, -, h3, h4, -, ra, rb, hs⟩ := h
  obtain ⟨hrange, ⟨j, hj⟩, -⟩ := hr.2.1 e _ hs
  have hχ : 0 < chi k := chi_pos' hk
  have hpos : 0 < e.sign * g.height k := hg.2.2
  have hge : |D| ≤ e.sign * g.height k := by
    have e1 : e.sign * g.height k = |g.height k| := by
      cases e
      · have h5 : 0 < -1 * g.height k := hpos
        show -1 * g.height k = _
        rw [abs_of_neg (by linarith)]; ring
      · have h5 : 0 < 1 * g.height k := hpos
        show 1 * g.height k = _
        rw [abs_of_pos (by linarith)]; ring
    rw [e1, hj, hD]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · have h6 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
      have h7 : |(j : ℝ) * period k| = |(j : ℝ)| * (2 * π * chi k) := by
        rw [abs_mul, show period k = 2 * π * chi k from rfl, abs_of_pos (by positivity : 0 < 2 * π * chi k)]
      have h8 := abs_sub_abs_le_abs_sub ((j : ℝ) * period k) (-D)
      rw [abs_neg, sub_neg_eq_add, h7, add_comm] at h8
      nlinarith [Real.pi_pos, mul_pos Real.pi_pos hχ]
  have hup := (hT g hH e hg (by rw [← lp_range hk]; exact hrange.2)).up
  refine ⟨Ioo s₀ s₁, Ioo_mem_nhds h1 h2, Ioo t₀ t₁, Ioo_mem_nhds h3 h4, ?_⟩
  obtain ⟨-, -, hdiff, hinj, -⟩ := hC
  set E := (g.first k H').pos '' (Prod.fst '' (g.first k H').gateContacts (g.second k H'))
  have hsub : a.pos '' Ioo s₀ s₁ ∩ b.pos '' Ioo t₀ t₁ ⊆ C.map '' (E ∩ points C.cap) := by
    rintro _ ⟨⟨r, hr, rfl⟩, q, hq, hrq⟩
    have p1 := ra.pos r (Ioo_subset_Ioc_self hr)
    have p2 := rb.pos q (Ioo_subset_Ioc_self hq)
    have c1 := ra.cap r (Ioo_subset_Ioc_self hr)
    have c2 := rb.cap q (Ioo_subset_Ioc_self hq)
    refine ⟨_, ⟨⟨τ r, ⟨(τ r, σ q), ⟨rail_arc ra hr, rail_arc rb hq, ?_⟩, rfl⟩, rfl⟩, c1⟩, p1⟩
    exact hinj c1 c2 (by rw [p1, p2, hrq])
  refine (dimH_mono hsub).trans ((ExtMillerWu.dimH_image_open C.cap.isOpen hdiff inter_subset_right).trans
    ((dimH_mono inter_subset_left).trans (hup.trans (ENNReal.ofReal_le_ofReal ?_))))
  refine le_trans (le_of_eq ?_) (gd_le hk (abs_nonneg D) hge)
  rw [gd_eq]; unfold contactDimension
  show 2 - _ = _
  ring

/-- **The local dichotomy at a contact**, from the contact rule and small gate pairs. -/
theorem bd_of_box {T T' : GatePair → Set HField} (hT : ∀ g, T g ⊆ fineTest k g) {a b : Passage} {O : Window} {H : Fld O}
    (hk : flowing k) (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I)
    (hL : LocalRule k T' H a b s t) (hB : BoxRule k T a b s t) {D : ℝ} (hD : b.offset - a.offset = D)
    (hD0 : 0 < |D|) (hD1 : |D| < π * chi k) : Bd (gd k |D|) a.pos b.pos s t := by
  have hχ : 0 < chi k := chi_pos' hk
  have hn : ¬ a.raises b k 0 := by
    rintro ⟨j, hj⟩
    rw [hD, show period k = 2 * π * chi k from rfl] at hj
    have h1 : |D| = |(j : ℝ)| * (2 * π * chi k) := by
      rw [show D = -((j : ℝ) * (2 * π * chi k)) by linarith, abs_neg, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * π * chi k)]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp at h1; simp [h1] at hD0
    · have h6 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
      nlinarith [mul_pos Real.pi_pos hχ]
  have la := ha.arc s hs
  have lb := hb.arc t ht
  have hin : ¬ a.sameIn b s t := fun h1 =>
    hn (raises_of_out la lb ((matchedOut_iff ha hb hs ht).1 (hL.1 h1).2))
  have hrule := (hL.2.1 hin).2
  obtain ⟨e, d, hd⟩ := hrule.1
  obtain ⟨-, -, h4, h5, h6⟩ := hrule.2.1 e d hd
  rcases lt_trichotomy (e.sign * d) 0 with h7 | h7 | h7
  · obtain ⟨-, f, hf, hsw⟩ := h4.1 h7
    exact Or.inl ⟨e, f, hf, hsw⟩
  · exact absurd (raises_of_out la lb ((matchedOut_iff ha hb hs ht).1 (h5.1 h7))) hn
  · exact Or.inr (ld_of_box hT (hB hin e (h6.1 h7).1 (h6.1 h7).2 1 one_pos) hk hrule hD hD1.le)

end IGBlueprint.Lib.N40_3Fin
