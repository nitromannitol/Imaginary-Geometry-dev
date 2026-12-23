import IGBlueprint.Lib.N79_1FedTafSpt
import IGBlueprint.Lib.N79_1FedFib

/-!
# `follows_edge` of node 79.1: the event has probability one for a cap

`zset_of`: a path of a cap with the facts `CapOk` is in the event `Zset`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed.Cha
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {q ρ st C w v κ κ₀ x₁ ξ : ℝ} {o : Opening} {d : ℚ≥0} {x : DiskPair} {r : Radial}

theorem CapCh.shrink {Υ : ℂ → ℂ} {δ δ' : ℝ} (h : CapCh o Υ x₁ δ) (h0 : 0 < δ') (hle : δ' ≤ δ) : CapCh o Υ x₁ δ' :=
  have hs : ball (x₁ : ℂ) δ' ⊆ ball (x₁ : ℂ) δ := ball_subset_ball hle
  ⟨⟨⟨h0, h.good.cht.diff.mono hs, h.good.cht.inj.mono hs, fun x hx => h.good.cht.real x (hx.trans_le hle), fun z hz => h.good.cht.up z (hs hz)⟩,
    fun z hz => h.good.low z (hs hz), fun t ht => h.good.der t (ht.trans_le hle)⟩, fun z hz => h.sub z (hs hz), fun z hz => h.eq z (hs hz)⟩

/-- Around a real point of the cap with constant data there is a rational half disc. -/
theorem exists_spot (hv : o.valid) (hx : |x₁| < o.R) (hξ : capT o x₁ = ξ) {i : Fin 4}
    (h : ∀ᶠ x : ℝ in 𝓝 x₁, x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights q x = vals q ρ i) :
    ∃ c ε : ℚ, 0 < ε ∧ (ε : ℝ) ≤ 1 ∧ |ξ + c| < ε ∧ ∃ Υ x₀ δ, Spot q ρ o i c ε Υ x₀ δ := by
  obtain ⟨Υ, δ, hc⟩ := exists_cap hv hx
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 h
  have hδ := hc.good.cht.pos
  have hc' := hc.shrink (lt_min hδ hη) (min_le_left _ _)
  set δ' := min δ η
  have hδ' : 0 < δ' := lt_min hδ hη
  have hmem : (x₁ : ℂ) ∈ ball (x₁ : ℂ) δ' := mem_ball_self hδ'
  have hop : IsOpen (Υ '' ball (x₁ : ℂ) δ') := N24_3Fin.isOpen_image isOpen_ball hc'.good.cht.diff hc'.good.cht.inj
  obtain ⟨σ, hσ, hσ'⟩ := Metric.isOpen_iff.1 hop _ (mem_image_of_mem Υ hmem)
  have e : Υ x₁ = ξ := by rw [hc'.eq _ hmem (by simp), hξ]
  obtain ⟨ε, e1, e2⟩ := exists_rat_btwn (show (0:ℝ) < min (σ / 4) 1 from lt_min (by linarith) one_pos)
  have e3 := e2.trans_le (min_le_left _ _)
  obtain ⟨c, f1, f2⟩ := exists_rat_btwn (show -ξ - ε < -ξ by linarith)
  have f3 : |ξ + c| < ε := by rw [abs_lt]; constructor <;> linarith
  refine ⟨c, ε, by exact_mod_cast e1, (e2.trans_le (min_le_right _ _)).le, f3, Υ, x₁, δ', hc', e1, fun ζ hζ => hσ' ?_, fun x hx => h1 ?_⟩
  · rw [mem_ball, dist_eq_norm, e, show ζ - ξ = (ζ + (c : ℝ)) - ((ξ + c : ℝ) : ℂ) by push_cast; ring]
    have := norm_sub_le (ζ + ((c : ℝ) : ℂ)) ((ξ + c : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  · rw [Real.dist_eq]; exact hx.trans_le (min_le_right _ _)

/-- The limit point is a point of the path. -/
theorem at_time (hA : AllGen x.1.W) (h : At d x ξ) : ∃ u₀ : ℝ≥0, u₀ ≤ d ∧ 0 < u₀ ∧ radialCoverTip x.1.W u₀ = ξ := by
  have hcT := N23_1Fin.continuous_coverTip hA
  have hK : IsCompact (radialCoverTip x.1.W '' Icc 0 (d : ℝ≥0)) := isCompact_Icc.image hcT
  have hcl : (ξ : ℂ) ∈ closure (radialCoverTip x.1.W '' Icc 0 (d : ℝ≥0)) := by
    rw [Metric.mem_closure_iff]
    intro e he
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
    obtain ⟨u, hu, hu'⟩ := h.2 m
    refine ⟨_, ⟨(u : ℝ≥0), ⟨zero_le, by exact_mod_cast hu⟩, rfl⟩, ?_⟩
    rw [tipZ_eq hA] at hu'
    rw [dist_comm, dist_eq_norm]; exact hu'.trans_lt hm
  obtain ⟨u, hu, e⟩ := hK.isClosed.closure_subset hcl
  refine ⟨u, hu.2, pos_iff_ne_zero.2 fun h0 => h.1 ?_, e⟩
  rw [h0, N23_1.radialCoverTip_zero hA.cont (N23_1Fin.AllGen.gen0 hA 0)] at e
  exact (Complex.ofReal_injective e).symm

/-- Outside a time interval around its contact an injective path is away from the point. -/
theorem off_of (hA : AllGen x.1.W) (hi : Function.Injective (radialCoverTip x.1.W)) {u₀ : ℝ≥0} (e : radialCoverTip x.1.W u₀ = ξ) {a b : ℚ}
    (ha : (a : ℝ) < u₀) (hb : (u₀ : ℝ) < b) : Off d a b x ξ := by
  have hcT := N23_1Fin.continuous_coverTip hA
  set K : Set ℝ≥0 := Icc 0 ((2 * d : ℚ≥0) : ℝ≥0) ∩ {u | (u : ℝ) ≤ a ∨ (b : ℝ) ≤ u} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right
    ((isClosed_le NNReal.continuous_coe continuous_const).union (isClosed_le continuous_const NNReal.continuous_coe))
  have hf : Continuous fun u : ℝ≥0 => ‖radialCoverTip x.1.W u - ξ‖ := (hcT.sub continuous_const).norm
  have hpos : ∀ u ∈ K, 0 < ‖radialCoverTip x.1.W u - ξ‖ := fun u hu => by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have : u = u₀ := hi (h.trans e.symm)
    rcases hu.2 with h1 | h1 <;> rw [this] at h1 <;> linarith
  have key : ∃ m > 0, ∀ u ∈ K, m ≤ ‖radialCoverTip x.1.W u - ξ‖ := by
    rcases K.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun u hu => by rw [h0] at hu; exact absurd hu (notMem_empty _)⟩
    · obtain ⟨u₁, h1, h2⟩ := hKc.exists_isMinOn h0 hf.continuousOn
      exact ⟨_, hpos u₁ h1, fun u hu => h2 hu⟩
  obtain ⟨m, hm, h1⟩ := key
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
  refine ⟨n, fun u hu h2 => ?_⟩
  rw [tipZ_eq hA]
  exact hn.le.trans (h1 _ ⟨⟨zero_le, by exact_mod_cast hu⟩, h2⟩)

/-- **From the cap to the event.** -/
theorem zset_of (hA : AllGen x.1.W) (hi : Function.Injective (radialCoverTip x.1.W)) (ho : Opn o) (ha : o.a = CircleWord.reciprocal w v ρ)
    (hg : v + 2 * π - w ∈ Icc 0 (2 * π)) (hk : CapOk q ρ st o (o.inv (cis v)).re x) (hcn : CapNear κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80)
    (h61 : 61 * κ₀ < κ) (hd2 : (2 * d : ℝ) ≤ κ₀^2) : x ∈ Zset q ρ st κ₀ d := by
  intro hsh ξ hat
  have hv := ho.valid
  have hR := hv.2.1
  have hz : 0 < o.z.im := by linarith [hv.2.2.1]
  obtain ⟨u₀, hu, hu0, hT⟩ := at_time hA hat
  have hd : (0 : ℝ≥0) < d := hu0.trans_le hu
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  -- the short time
  have hsh' : ∀ u : ℝ≥0, u ≤ ((2 * d : ℚ≥0) : ℝ≥0) → |x.1.W u - x.1.W 0| ≤ κ₀ := fun u hu => by
    have := short_all hA.cont hsh hu; simpa using this
  have hN : ∀ u : ℝ≥0, (u : ℝ) ≤ 2 * d → ‖o.inv (x.1.tip u)‖ < o.R ∧ 0 ≤ (o.inv (x.1.tip u)).im ∧
      ((radialCoverTip x.1.W u).im = 0 → (o.inv (x.1.tip u)).im = 0) ∧ capT o (o.inv (x.1.tip u)) = radialCoverTip x.1.W u := fun u hu =>
    near0 hcn ho hk.reg hκ h80 h61 (hu.trans hd2) fun u' hu' => hsh' u' (hu'.trans (by rw [← NNReal.coe_le_coe]; push_cast; exact hu))
  obtain ⟨g1, g2, g3⟩ := capP_facts hv hk.reg
  set T : ℝ := (o.time x.1 : ℝ) with hTd
  have g := N24_1Fin.geo_of_valid hv
  have hex := hk.reg.exit_spec g.z_big g.R_pos
  have hT0 : 0 < T := by have := hex.1; rw [hTd]; exact_mod_cast this
  have hTl : (2 * d : ℝ) < T := by
    by_contra h
    have h1 := (hN (o.time x.1) (not_lt.1 h)).1
    exact absurd hex.2.2.1 (ne_of_lt h1)
  have hcap : ∀ s : ℝ, 0 ≤ s → capP o x.1 (s / T) = o.inv (x.1.tip s.toNNReal) := fun s hs => by
    unfold capP; rw [← hTd, mul_div_cancel₀ _ hT0.ne']
  -- the contact point
  have hur : (u₀ : ℝ) ≤ d := by exact_mod_cast hu
  have hu0r : (0 : ℝ) < u₀ := by exact_mod_cast hu0
  obtain ⟨n1, n2, n3, n4⟩ := hN u₀ (by linarith)
  set x₁ : ℝ := (o.inv (x.1.tip u₀)).re with hx₁
  have hxe : o.inv (x.1.tip u₀) = x₁ := Complex.ext rfl (by rw [n3 (by rw [hT]; simp)]; simp)
  rw [hxe] at n1 n4
  have hxR : |x₁| < o.R := by rwa [Complex.norm_real, Real.norm_eq_abs] at n1
  have hξ : capT o x₁ = ξ := n4.trans hT
  have hx0 : x₁ ≠ 0 := fun h0 => hat.1 (by
    have h1 := (hN 0 (by rw [NNReal.coe_zero]; linarith)).2.2.2
    have h2 := hcap 0 le_rfl
    rw [zero_div, g2, Real.toNNReal_zero] at h2
    rw [← h2, N23_1.radialCoverTip_zero hA.cont (N23_1Fin.AllGen.gen0 hA 0)] at h1
    rw [h0, Complex.ofReal_zero, h1] at hξ
    exact (Complex.ofReal_injective hξ).symm)
  have ht0 : (u₀ : ℝ) / T ∈ Ioo (0:ℝ) 1 := ⟨by positivity, (div_lt_one hT0).2 (by linarith)⟩
  have hγ : capP o x.1 (u₀ / T) = x₁ := (hcap _ u₀.coe_nonneg).trans (by rw [Real.toNNReal_coe, hxe])
  -- it is not the mark
  have hcut : o.cut x.1 = Curve.ofFun fun t => pt (capP o x.1 t) := rfl
  have hin : pt (x₁ : ℂ) ∈ (o.cut x.1).trace := by
    obtain ⟨ψ, -, -, k3, -, -, -, k6⟩ := N11_1FinFin.clock_exists (F := fun t => pt (capP o x.1 t)) (OnePoint.continuous_coe.comp_continuousOn g1)
    have mt := Ioo_subset_Icc_self ht0
    exact ⟨ψ _, k3 mt, by rw [hcut, k6 _ mt, hγ]⟩
  have hmark : ∀ n : ℤ, (o.lift x₁).im ≠ v + n * (2 * π) := fun n e => by
    have h3 : (x₁ : ℂ) ∈ ball (0 : ℂ) (3 * o.R) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    have h4 := capT_exp hv h3
    rw [capT_real hv (by linarith), e] at h4
    have h5 : o.f x₁ = cis v := by
      rw [← h4]; unfold cis
      rw [show Complex.I * ((v + n * (2 * π) : ℝ) : ℂ) = ((v : ℝ) : ℂ) * Complex.I + n * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h6 : (o.inv (cis v)).re = x₁ := by rw [← h5, (N29_1.opening_inv_f_real o hz x₁).2]; simp
    exact hk.miss (h6 ▸ hx0) (h6 ▸ hin)
  obtain ⟨i, hw⟩ := arc_data (q := q) ha hv hg hxR hx0 (by simpa using hmark 0) (by simpa using hmark 1)
  obtain ⟨c, ε, e1, e2, e3, hS⟩ := exists_spot hv hxR hξ hw
  obtain ⟨Υ, x₀, δ, S, hf, hh⟩ := hk.spot i c ε hS
  obtain ⟨r1, r2⟩ := S.reads hv hxR hξ e3
  obtain ⟨y, hy, t₁, t₂, -, m1, m2, m3, m4, -, m6, m7⟩ := hitg_param g1 S.chart.good.cht hh ht0 hγ (by rw [g2]; exact_mod_cast hx0.symm)
    (fun e => by rw [e, Complex.norm_real, Real.norm_eq_abs] at g3; linarith) r1
    (by rw [r2, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact e3) ht0.1
    (show (u₀ : ℝ) / T < 2 * d / T by gcongr; linarith)
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn ((lt_div_iff₀ hT0).1 m2)
  obtain ⟨b, b1, b2⟩ := exists_rat_btwn ((div_lt_iff₀ hT0).1 m3)
  have a3 : (0:ℝ) < a := (mul_pos m1 hT0).trans a1
  have b3 : (b : ℝ) < 2 * d := b2.trans ((lt_div_iff₀ hT0).1 m4)
  have hab : (a : ℝ) < b := a2.trans b1
  refine ⟨i, c, ε, y, a, b, ⟨e1, e2, hy.1, hy.2, by exact_mod_cast a3, by exact_mod_cast hab, b3.le⟩, off_of hA hi hT a2 b1, hf, ?_⟩
  have w1 : t₁ ≤ a / T := (le_div_iff₀ hT0).2 a1.le
  have w2 : (b : ℝ) / T ≤ t₂ := (div_le_iff₀ hT0).2 b2.le
  have h7 := m7 (a / T) (b / T) w1 (by gcongr) w2
  convert h7 using 1
  refine N32_3Fin.ofFun_congr fun u hu => ?_
  have h8 : (a : ℝ) / T + (b / T - a / T) * u = (a + (b - a) * u) / T := by field_simp
  have s1 : (a : ℝ) ≤ a + (b - a) * u := by nlinarith [hu.1]
  have s2 : (a : ℝ) + (b - a) * u ≤ b := by nlinarith [hu.2]
  have h9 := m6 ((a + (b - a) * u) / T) ⟨w1.trans (by gcongr), (by gcongr : _ ≤ (b : ℝ) / T).trans w2⟩
  have h10 := hN (a + (b - a) * u : ℝ).toNNReal (by rw [Real.coe_toNNReal _ (a3.le.trans s1)]; linarith)
  show pt _ = pt _
  rw [h8, S.chart.eq _ h9.1 h9.2, hcap _ (a3.le.trans s1), h10.2.2.2, tipZ_eq hA]

end IGBlueprint.Lib.N79_1Fed.Taf
