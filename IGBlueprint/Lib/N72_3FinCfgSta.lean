import IGBlueprint.Lib.N72_3FinCfgPla

/-!
# Node 72.3, `CfgStep`: the clauses of `Root` without the path

For `Zb` (the walls from the root) and `filled (Zb ..) q = Zf ..`: `cone_cont`, `inside`, `disks_sub`, `rise`, `near`, `order`, `last_disk` (the last disk with its base and the side of its cell).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap Cell loop pk lineArc lineArc_mid Diam)
open IGBlueprint.Lib.N48_4Fin (Str Con sig_mem lt_sig arc_sig sig_lt)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open Real (sigmoid)

local notation "I" => unitInterval

theorem ptsc_cont : Continuous fun z => pt (sc z) := OnePoint.continuous_coe.comp sch.continuous
theorem ptsc_inj : Injective fun z => pt (sc z) := OnePoint.coe_injective.comp sc_inj

theorem cl_half {z : ℂ} (hz : z.re ≤ 0) : pt (sc z) ∈ closure half := by
  have h1 : z ∈ closure Hl := by
    show z ∈ closure {z : ℂ | z.re < 0}
    rw [Complex.closure_setOf_re_lt]; exact hz
  refine closure_mono ?_ (image_closure_subset_closure_image ptsc_cont ⟨z, h1, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, sc_H.2 hw, rfl⟩

theorem cl_pole : pole ∈ closure half := N4_5.pole_mem_closure_half

theorem raw_sc (v : ℂ) : ConeCollision.raw (pt (sc v)) = pt (Complex.exp v) := by
  unfold ConeCollision.raw
  rw [if_neg (show pt (sc v) ≠ pole from OnePoint.coe_ne_infty _)]
  congr 2
  show _ * sc v = v
  unfold sc fullTurn
  rw [mul_div_assoc', div_eq_iff (by push_cast; simp [Real.pi_ne_zero])]
  push_cast; ring

theorem raw_pole : ConeCollision.raw pole = pt 0 := if_pos rfl

theorem wp_rise {f : ℝ → ℂ} (hf : ProperLine f) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : (wp f σ).interiorStart := by
  obtain ⟨ψ, W⟩ := exists_wc hf hσ
  obtain ⟨M, hM⟩ := (hf.lo.eventually (eventually_lt_atBot 0)).exists_forall_of_atBot
  have m1 : min (sigmoid M) (σ / 2) ∈ Ioo 0 σ := ⟨lt_min (sig_mem M).1 (by linarith [hσ.1]), (min_le_right _ _).trans_lt (by linarith [hσ.1])⟩
  have m2 := Ioo_subset_Icc_self m1
  have m0 : (0:ℝ) ∈ Icc 0 σ := ⟨le_rfl, hσ.1.le⟩
  refine ⟨ψ (min (sigmoid M) (σ / 2)), ⟨?_, ?_⟩, ?_⟩
  · rw [← W.zero]; exact W.mono m0 m2 m1.1
  · rw [← W.one]; exact W.mono m2 ⟨hσ.1.le, le_rfl⟩ m1.2
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t, ht, rfl⟩ := W.surj u ⟨hu.1.le, hu.2.trans (W.mem _ m2).2⟩
    have h1 : 0 < t := by
      rcases ht.1.eq_or_lt with h2 | h2
      · exact absurd hu.1 (by rw [← h2, W.zero]; exact lt_irrefl _)
      · exact h2
    have h2 : t ≤ min (sigmoid M) (σ / 2) := (W.mono.le_iff_le ht m2).1 hu.2
    have h3 : t ∈ Ioo (0:ℝ) 1 := ⟨h1, ht.2.trans_lt hσ.2⟩
    rw [W.run t ht, wf_mid f h3]
    refine ⟨_, sc_H.2 (hM _ ?_), rfl⟩
    rw [← sig_le, sig_lt h3]; exact h2.trans (min_le_left _ _)

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

namespace Cy

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

theorem inside : (Zf a b E x₀ y₁ q).closed ⊆ closure half := by
  rw [h.closed_eq]
  rintro _ (rfl | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
  · exact cl_pole
  · exact cl_half (h.bn_re hz)

theorem disks_sub : ∀ C ∈ (Zf a b E x₀ y₁ q).disks, C.U ⊆ half := by
  rw [h.disksF]
  rintro _ ⟨s₀, s₁, t₀, t₁, hc, h1, rfl⟩ _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨_, sc_H.2 (h.cell_left (sig_mem _) (lt_sig _) hc h1 hz), rfl⟩

theorem order : ∀ u ∈ (Zb a b E x₀ y₁ q).contacts, ∀ v ∈ (Zb a b E x₀ y₁ q).contacts, (Zb a b E x₀ y₁ q .right).precedes u v ↔ (Zb a b E x₀ y₁ q .left).precedes u v :=
  fun u hu v hv => (order_bp h.str (sig_mem _) (sig_mem _) u hu v hv).symm

/-- **The band ends at the pole.** -/
theorem cone_cont : ContinuousOn ConeCollision.raw (Zf a b E x₀ y₁ q).closed := by
  rw [h.closed_eq]
  rintro _ (rfl | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
  · rw [ContinuousWithinAt, raw_pole]
    intro V hV
    have h1 : Tendsto (fun z => pt (Complex.exp z)) (comap Complex.re atBot) (𝓝 (pt 0)) :=
      (OnePoint.continuous_coe.tendsto _).comp Complex.tendsto_exp_comap_re_atBot
    obtain ⟨O, hO, h2⟩ := h1 hV
    obtain ⟨R, hR⟩ := mem_atBot_sets.1 hO
    set Q := Bn a b E x₀ y₁ q ∩ {z | R ≤ z.re}
    obtain ⟨C, hC⟩ := im_bdd h.str |R|
    have h3 : IsCompact Q := by
      refine Metric.isCompact_of_isClosed_isBounded (h.bn_closed.inter (isClosed_le continuous_const Complex.continuous_re)) ?_
      refine isBounded_iff_forall_norm_le.2 ⟨|R| + C, fun z hz => (Complex.norm_le_abs_re_add_abs_im z).trans ?_⟩
      have h4 : |z.re| ≤ |R| := by rw [abs_of_nonpos (h.bn_re hz.1), abs_of_nonpos (hz.2.trans (h.bn_re hz.1))]; exact neg_le_neg hz.2
      exact add_le_add h4 (hC z (h.bn_sub hz.1) h4)
    have h5 : ((fun z => pt (sc z)) '' Q)ᶜ ∈ 𝓝 pole := (h3.image ptsc_cont).isClosed.isOpen_compl.mem_nhds fun ⟨z, _, h6⟩ => OnePoint.coe_ne_infty _ h6
    refine mem_map.2 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds h5, self_mem_nhdsWithin] with x h6 h7
    rcases h7 with rfl | ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · show ConeCollision.raw pole ∈ V; rw [raw_pole]; exact mem_of_mem_nhds hV
    · show ConeCollision.raw (pt (sc z)) ∈ V
      rw [raw_sc]
      exact h2 (hR _ (le_of_lt (not_le.1 fun h8 => h6 ⟨z, ⟨hz, h8⟩, rfl⟩)))
  · refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (ConeCollision.raw ∘ pt) (sc z) := by
      have : ConeCollision.raw ∘ pt = fun w => pt (Complex.exp (w * (fullTurn * Complex.I))) := by
        funext w; conv_lhs => rw [← sc_back w]
        exact raw_sc _
      rw [this]
      exact (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun w : ℂ => Complex.exp (w * (fullTurn * Complex.I)))).continuousAt
    exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 h1

theorem rise (k : Side) : (Zb a b E x₀ y₁ q k).interiorStart := by
  cases k
  · exact wp_rise h.line_g (sig_mem _)
  · exact wp_rise h.line_f (sig_mem _)

/-- **The contacts next to the pole.** -/
theorem near (h1 : ∀ x : ℝ, ∃ y < x, a.pos y ∈ range b.pos) : ∀ t ∈ Ioo (0 : ℝ) 1, ((Zb a b E x₀ y₁ q .left).run '' Ioo 0 t ∩ (Zb a b E x₀ y₁ q).contacts).Nonempty := by
  intro t ht
  obtain ⟨ψ, W⟩ := exists_wc h.line_g (sig_mem x₀)
  obtain ⟨u, hu, rfl⟩ := W.surj t (Ioo_subset_Icc_self ht)
  have hu0 : 0 < u := by
    rcases hu.1.eq_or_lt with h2 | h2
    · exact absurd ht.1 (by rw [← h2, W.zero]; exact lt_irrefl _)
    · exact h2
  have hu1 : u ∈ Ioo (0:ℝ) 1 := ⟨hu0, hu.2.trans_lt (sig_mem _).2⟩
  set X := N29_5Fin.lt u
  have hX : X ≤ x₀ := by rw [← sig_le, sig_lt hu1]; exact hu.2
  obtain ⟨R, hR⟩ : ∃ R, ∀ x ≥ X, R < (b.pos x).re := by
    obtain ⟨N, hN⟩ := (h.lb.hi.eventually (eventually_gt_atTop 0)).exists_forall_of_atTop
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := X) (b := N)).exists_bound_of_continuousOn (Complex.continuous_re.comp h.lb.cont).continuousOn
    refine ⟨min 0 (-C - 1), fun x hx => ?_⟩
    rcases le_total N x with h3 | h3
    · exact (min_le_left _ _).trans_lt (hN x h3)
    · have := (abs_le.1 (hC x ⟨hx, h3⟩)).1
      exact (min_le_right _ _).trans_lt (by simp only [comp_apply] at this; linarith)
  obtain ⟨N, hN⟩ := (h.la.lo.eventually (eventually_lt_atBot R)).exists_forall_of_atBot
  obtain ⟨y, hy, x, hx⟩ := h1 (min N y₁)
  have h2 : x < X := not_le.1 fun h3 => absurd (hR x h3) (not_lt.2 (by rw [hx]; exact le_of_lt (hN y (hy.le.trans (min_le_left _ _)))))
  have h3 := h.con_of (hy.trans_le (min_le_right _ _)) (h2.trans_le hX) hx.symm
  have m1 : sigmoid x ∈ Icc 0 (sigmoid x₀) := ⟨(sig_mem _).1.le, sig_le.2 (h2.le.trans hX)⟩
  have h4 : sigmoid x < u := by rw [← sig_lt hu1, sig_iff]; exact h2
  refine ⟨wf (Gl b E x₀) (sigmoid x), ⟨ψ (sigmoid x), ⟨?_, W.mono m1 hu h4⟩, W.run _ m1⟩, ?_⟩
  · rw [← W.zero]; exact W.mono ⟨le_rfl, (sig_mem _).1.le⟩ m1 (sig_mem _).1
  · refine (con_bp h.str (sig_mem _) (sig_mem _) _).2 ⟨sigmoid y, ⟨(sig_mem _).1.le, sig_le.2 (hy.le.trans (min_le_right _ _))⟩, sigmoid x, m1, ?_, ?_⟩
    · rw [arc_sig, arc_sig, h3]
    · rw [wf_sig, wf_sig, h3]

/-- **The base of the last disk.** -/
theorem base {s₀ t₀ : ℝ} (hc : Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ (sigmoid (y₁ + 1)) t₀ (sigmoid x₀)) (h0 : s₀ < sigmoid y₁) :
    realPt '' Icc q 0 ⊆ frontier (ch (Fl a b E y₁ q) (Gl b E x₀) s₀ (sigmoid (y₁ + 1)) t₀ (sigmoid x₀)).U := by
  have hq := h.hq.2
  rw [← closure_Ioo hq.ne]
  refine (image_closure_subset_closure_image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).trans (closure_minimal ?_ isClosed_frontier)
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨h1, h2, h3⟩ := h.seg (Ioo_subset_Icc_self hr)
  have h4 : pt (sc (ax r)) = pt ((r : ℝ) : ℂ) := by rw [sc_ax]
  have h5 : 0 < r / q := div_pos_of_neg_of_neg hr.2 hq
  show pt ((r : ℝ) : ℂ) ∈ _
  rw [← h4, frontier_eq_closure_inter_closure]
  constructor
  · have h6 := h.arc_cl hc (u := sigmoid (y₁ + (1 - r / q))) ⟨h0.trans_le (sig_le.2 (by linarith)), sig_iff.2 (by linarith)⟩
    rw [lt_sig, h3] at h6
    have h7 := image_closure_subset_closure_image ptsc_cont ⟨_, h6, rfl⟩
    rw [← image_image (g := pt) (f := sc)] at h7
    exact h7
  · refine subset_closure ?_
    rintro ⟨_, ⟨z, hz, rfl⟩, h6⟩
    obtain rfl := ptsc_inj h6
    exact (show (ax r).re < 0 from h.cell_left (sig_mem _) (lt_sig _) hc le_rfl hz).ne (ax_re r)

theorem ends : (Zb a b E x₀ y₁ q .right).finish = realPt q ∧ (Zb a b E x₀ y₁ q .left).finish = realPt 0 ∧ ∀ k, (Zb a b E x₀ y₁ q k).start = pole ∧ (Zb a b E x₀ y₁ q k).Simple := by
  have S := h.str
  obtain ⟨h1, h2⟩ := finish_bp S (sig_mem y₁) (sig_mem x₀)
  refine ⟨h1.trans ?_, h2.trans ?_, fun k => ⟨start_bp S (sig_mem _) (sig_mem _) k, ?_⟩⟩
  · rw [wf_sig, fl_y₁, sc_ax]; rfl
  · rw [wf_sig, gl_x₀, ← ax_zero, sc_ax]; rfl
  · cases k
    · exact (exists_wc h.line_g (sig_mem x₀)).choose_spec.simple
    · exact (exists_wc h.line_f (sig_mem y₁)).choose_spec.simple

theorem enter : wf (Fl a b E y₁ q) (sigmoid (y₁ + 1)) = realPt 0 := by rw [wf_sig, fl_root, ← ax_zero, sc_ax]; rfl

end Cy

end IGBlueprint.Lib.N72_3Fin.Cfg
