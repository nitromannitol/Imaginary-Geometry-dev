import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N5_3PairCellGeometry
import IGBlueprint.Lib.N5_3ShoreGeometry
import IGBlueprint.Lib.N6_6Region
import IGBlueprint.Lib.N29_3R
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4TwoSlitChain

/-!
# Node 27.4, part 45: concrete side-pocket extraction, single-slit `retChart`, automatic `bv` tip
identification, and zero-extra-data `twoSlit_order_and_zero_winding_of_pasted`

Discharges ALL remaining auxiliary geometric arguments of `N27_4TwoSlitChain.twoSlit_order_and_zero_winding`:
* `exists_side_pocket_of_simple_interior`: for ANY simple interior half-chord `c`
  (`c.Simple`, `halfChord c`, `MapsTo c.run (Ioo 0 1) half`), extracts concrete pockets `p_L, p_R`
  (`p_L.ofChord c ∧ p_L.side = .left`, `p_R.ofChord c ∧ p_R.side = .right`) such that:
  - EVERY connected component of `H \ c.finiteTrace` is unbounded (`hcomps_unb`),
  - EVERY `x < 0` has a half-disk `ball x r ∩ H ⊆ points p_L.dom` (`hUL_far`),
  - EVERY `x > 0` has a half-disk `ball x r ∩ H ⊆ points p_R.dom` (`hUR_far`).
* `exists_singleSlit_retChart`: applies `Supp7.exists_retChart` with dummy slit `0` to any simple
  interior generated stage `a` at `s > 0`, producing `(w₀, ψ₀)` with `hψ_cont`, `hψ_bij`,
  `hg_ψ`, `hψ_tip`, and `hg_lim`.
* `bv_eq_tip_of_free_and_lim`: deduces `N29_3R.bv g_E w₀ = (u₀ : ℂ)` automatically from local
  freedom of `E` at `w₀`, `ψ w → a.η s₁` as `w → u₀` in `H`, and `g_A z → w₀` as `z → a.η s₁`.
* `twoSlit_order_and_zero_winding_of_pasted`: combines Parts 22, 35, 40–45 into a ZERO-extra-data
  theorem taking ONLY `(S_L, S_R)` simple interior generated with `Pasted S_L.path S_R.path .right`,
  `Pasted S_R.path S_L.path .left`, `ActiveCapSep S_L S_R t_L t_R`, and `S_R.η s_R ∉ S_L.path.trace`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

theorem isComp_sub_dom {A U : Set ℂ} (h : IsComp A U) : U ⊆ A := by
  obtain ⟨z, -, rfl⟩ := h; exact connectedComponentIn_subset _ _

theorem isComp_preconn_dom {A U : Set ℂ} (h : IsComp A U) : IsPreconnected U := by
  obtain ⟨z, -, rfl⟩ := h; exact isPreconnected_connectedComponentIn

theorem isComp_max_dom {A U V : Set ℂ} (h : IsComp A U) (hV : IsPreconnected V) (hVA : V ⊆ A)
    (hm : (U ∩ V).Nonempty) : V ⊆ U := by
  obtain ⟨z, -, rfl⟩ := h
  obtain ⟨w, hwU, hwV⟩ := hm
  rw [connectedComponentIn_eq hwU]
  exact hV.subset_connectedComponentIn hwV hVA

/-! ### 1. Side pockets and unboundedness of complement components for a simple interior chord -/

/-- For any simple interior half-chord `c`, every pocket `p` (`p.ofChord c`) has `p.first = 0`,
`p.last = 1`, and unbounded `points p.dom`. -/
theorem pocket_ends_and_unbounded {c : Curve} {p : Pocket}
    (hc_half : halfChord c) (hc_int : MapsTo c.run (Ioo (0 : ℝ) 1) half)
    (hp : p.ofChord c) :
    p.first = 0 ∧ p.last = 1 ∧ ¬ Bornology.IsBounded (points p.dom) := by
  have hct := N5_3.side_contacts hp rfl
  have hf0 : p.first = 0 := by
    rcases eq_or_lt_of_le hct.1.1.1 with h | hpos
    · exact h.symm
    · exfalso
      have hlt1 : p.first < 1 := hp.2.1.trans_le hct.2.1.2
      have hmemH := hc_int ⟨hpos, hlt1⟩
      rcases N5_3.shore_cases hct.1.2 with hpol | ⟨x, -, hx⟩
      · obtain ⟨z, _, hz⟩ := hmemH; exact OnePoint.coe_ne_infty z (hz.trans hpol)
      · obtain ⟨z, hzH, hz⟩ := hmemH
        have : z = (x : ℂ) := OnePoint.coe_injective (hz.trans hx)
        rw [this] at hzH; exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (x : ℂ).im from hzH)
  have hl1 : p.last = 1 := by
    rcases eq_or_lt_of_le hct.2.1.2 with h | hlt
    · exact h
    · exfalso
      have hgt0 : 0 < p.last := hct.1.1.1.trans_lt hp.2.1
      have hmemH := hc_int ⟨hgt0, hlt⟩
      rcases N5_3.shore_cases hct.2.2 with hpol | ⟨x, -, hx⟩
      · obtain ⟨z, _, hz⟩ := hmemH; exact OnePoint.coe_ne_infty z (hz.trans hpol)
      · obtain ⟨z, hzH, hz⟩ := hmemH
        have : z = (x : ℂ) := OnePoint.coe_injective (hz.trans hx)
        rw [this] at hzH; exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (x : ℂ).im from hzH)
  refine ⟨hf0, hl1, fun hbdd => ?_⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
  have hK_closed : IsClosed (pt '' Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R |>.image OnePoint.continuous_coe).isClosed
  have hon_sub : onSphere p.dom ⊆ pt '' Metric.closedBall (0 : ℂ) R := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hR hz, rfl⟩
  have hcl_sub : closure (onSphere p.dom) ⊆ pt '' Metric.closedBall (0 : ℂ) R :=
    closure_minimal hon_sub hK_closed
  -- `p.chart pole = c.run p.last = c.run 1 = pole`, and `pole ∈ closure half`, so `pole ∈ closure (onSphere p.dom)`!
  have hpole_cl : pole ∈ closure (onSphere p.dom) := by
    rw [← N6_6Branch.closed_image hp]
    refine ⟨pole, ?_, ?_⟩
    · have hpole_half : pole ∈ closure half := by
        rw [_root_.mem_closure_iff]
        intro U hU hpoleU
        rw [OnePoint.isOpen_iff_of_mem hpoleU] at hU
        obtain ⟨M, hM⟩ := hU.2.isBounded.subset_closedBall (0 : ℂ)
        let z : ℂ := ((max M 0 + 1 : ℝ) : ℂ) * Complex.I
        refine ⟨pt z, ?_, ⟨z, by change 0 < z.im; simp [z]; linarith [le_max_right M 0], rfl⟩⟩
        by_contra hnot
        have hzM : ‖z‖ ≤ M := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM (show z ∈ ((↑) : ℂ → OnePoint ℂ) ⁻¹' Uᶜ from hnot)
        have hzn : ‖z‖ = max M 0 + 1 := by
          show ‖((max M 0 + 1 : ℝ) : ℂ) * Complex.I‖ = max M 0 + 1
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (show 0 < max M 0 + 1 by linarith [le_max_right M 0])]
        linarith [le_max_left M 0]
      exact hpole_half
    · have h1 := hp.2.2.2.2.1.1.2.2
      rw [hl1] at h1
      exact h1.trans hc_half.2.1
  obtain ⟨z, _, hz⟩ := hcl_sub hpole_cl
  exact OnePoint.coe_ne_infty z hz

/-- For any simple interior half-chord `c`:
1. Every point `z ∈ H \ c.finiteTrace` lies in an unbounded preconnected component of `H \ c.finiteTrace`.
2. There exist concrete pockets `p_L` (`p_L.side = .left`) and `p_R` (`p_R.side = .right`) such that
   EVERY `x < 0` has a half-disk `ball (x : ℂ) r ∩ H ⊆ points p_L.dom`, and
   EVERY `x > 0` has a half-disk `ball (x : ℂ) r ∩ H ⊆ points p_R.dom`! -/
theorem exists_side_pockets_of_simple_interior {c : Curve}
    (hc_simp : c.Simple) (hc_half : halfChord c) (hc_int : MapsTo c.run (Ioo (0 : ℝ) 1) half) :
    (∀ z ∈ QuantumZipper.H \ c.finiteTrace,
      ∃ C : Set ℂ, z ∈ C ∧ C ⊆ QuantumZipper.H \ c.finiteTrace ∧
        IsPreconnected C ∧ ¬ Bornology.IsBounded C) ∧
    (∃ p_L : Pocket, p_L.ofChord c ∧ p_L.side = .left ∧
      ¬ Bornology.IsBounded (points p_L.dom) ∧
      ∀ x : ℝ, x < 0 → ∃ r > 0, Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points p_L.dom) ∧
    (∃ p_R : Pocket, p_R.ofChord c ∧ p_R.side = .right ∧
      ¬ Bornology.IsBounded (points p_R.dom) ∧
      ∀ x : ℝ, 0 < x → ∃ r > 0, Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points p_R.dom) := by
  have hcomps : ∀ z ∈ QuantumZipper.H \ c.finiteTrace,
      ∃ C : Set ℂ, z ∈ C ∧ C ⊆ QuantumZipper.H \ c.finiteTrace ∧
        IsPreconnected C ∧ ¬ Bornology.IsBounded C := by
    intro z hz
    obtain ⟨p, hp, hpz⟩ := N5_3.exists_pocket_at ⟨hc_simp, hc_half⟩ ⟨⟨z, hz.1, rfl⟩, hz.2⟩
    obtain ⟨w, hw, hweq⟩ := hpz
    have hwz : w = z := OnePoint.coe_injective hweq
    exact ⟨points p.dom, hwz ▸ hw, isComp_sub_dom hp.2.2.2.1, isComp_preconn_dom hp.2.2.2.1,
      (pocket_ends_and_unbounded hc_half hc_int hp).2.2⟩
  -- For any real `x ≠ 0`, `realPt x ∉ c.trace`, so there is a half-disk `ball x r ∩ H ⊆ points p.dom`
  -- for a pocket `p` on the corresponding side (`x < 0 → .left`, `0 < x → .right`), and all `x` on
  -- the same open ray share the SAME component `points p.dom` by connectedness of the ray!
  have hreal_not : ∀ x : ℝ, x ≠ 0 → realPt x ∉ c.trace := fun x hx ⟨t, ht, htx⟩ => by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · have h0 : c.run 0 = pt 0 := hc_half.1
      rw [h0] at htx
      exact hx (Complex.ofReal_injective (OnePoint.coe_injective htx.symm))
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
      · have h1 : c.run 1 = pole := hc_half.2.1
        rw [h1] at htx
        exact OnePoint.coe_ne_infty (x : ℂ) htx.symm
      · obtain ⟨z, hzH, hzeq⟩ := hc_int ⟨hpos, hlt1⟩
        have hx_eq : z = (x : ℂ) := OnePoint.coe_injective (hzeq.trans htx)
        rw [hx_eq] at hzH; exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (x : ℂ).im from hzH)
  have hhalf_at : ∀ x : ℝ, x ≠ 0 → ∃ (p : Pocket) (r : ℝ),
      p.ofChord c ∧ 0 < r ∧ Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points p.dom ∧
      (x < 0 → p.side = .left) ∧ (0 < x → p.side = .right) := by
    intro x hx
    have htr_closed : IsClosed c.trace := (N4_1.isCompact_trace c).isClosed
    have hopen : IsOpen (pt ⁻¹' c.traceᶜ) := htr_closed.isOpen_compl.preimage OnePoint.continuous_coe
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hopen (x : ℂ) (hreal_not x hx)
    have hHx_sub : Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ QuantumZipper.H \ c.finiteTrace :=
      fun z ⟨hzb, hzH⟩ => ⟨hzH, hr_sub hzb⟩
    let z₀ : ℂ := (x : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
    have hz₀_in : z₀ ∈ Metric.ball (x : ℂ) r ∩ QuantumZipper.H := by
      refine ⟨?_, by change 0 < z₀.im; simp [z₀, half_pos hr]⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    obtain ⟨p, hp, hpz₀⟩ := N5_3.exists_pocket_at ⟨hc_simp, hc_half⟩
      ⟨⟨z₀, hz₀_in.2, rfl⟩, (hHx_sub hz₀_in).2⟩
    obtain ⟨w, hw, hweq⟩ := hpz₀
    have hz₀_dom : z₀ ∈ points p.dom := (OnePoint.coe_injective hweq) ▸ hw
    have hHx_conn : IsPreconnected (Metric.ball (x : ℂ) r ∩ QuantumZipper.H) :=
      ((convex_ball (x : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hHx_dom : Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points p.dom := by
      have hunion_conn := (isComp_preconn_dom hp.2.2.2.1).union' ⟨z₀, hz₀_dom, hz₀_in⟩ hHx_conn
      have hunion_sub := union_subset (isComp_sub_dom hp.2.2.2.1) hHx_sub
      exact subset_union_right.trans
        (isComp_max_dom hp.2.2.2.1 hunion_conn hunion_sub ⟨z₀, hz₀_dom, Or.inl hz₀_dom⟩)
    -- Show `realPt x ∈ closure (onSphere p.dom)`, forcing `realPt x ∈ p.base ⊆ p.side.physicalRay`!
    have hcl_x : realPt x ∈ closure (onSphere p.dom) := by
      have htend : Tendsto (fun ε : ℝ => pt ((x : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (realPt x)) := by
        have h1 : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
          have h2 : Continuous (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) :=
            continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          have h3 := (h2.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rwa [Complex.ofReal_zero, zero_mul, add_zero] at h3
        exact (OnePoint.continuous_coe.tendsto (x : ℂ)).comp h1
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε0, hεr⟩
      refine ⟨(x : ℂ) + (ε : ℂ) * Complex.I, hHx_dom ⟨?_, by change 0 < ((x : ℂ) + (ε : ℂ) * Complex.I).im; simp [hε0]⟩, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      exact hεr
    have hx_ray : realPt x ∈ p.side.physicalRay := by
      rcases N6_6Region.closed_cases hp hcl_x with hdom | hbase | hrun
      · exfalso; obtain ⟨z, hzH, hzeq⟩ := (N6_6Region.dom_in hp hdom).1
        have : z = (x : ℂ) := OnePoint.coe_injective hzeq
        rw [this] at hzH; exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (x : ℂ).im from hzH)
      · exact hp.2.2.2.2.2.1 hbase
      · exfalso; obtain ⟨t, ht, htx⟩ := hrun
        exact hreal_not x hx ⟨t, ⟨hp.1.trans ht.1, ht.2.trans hp.2.2.1⟩, htx⟩
    have hx_sign : 0 < p.side.sign * x := N9_8.mem_physicalRay.1 hx_ray
    refine ⟨p, r, hp, hr, hHx_dom, ?_, ?_⟩
    · intro hxlt; cases hs : p.side with
      | left => rfl
      | right => rw [hs, Side.sign] at hx_sign; linarith
    · intro hxgt; cases hs : p.side with
      | right => rfl
      | left => rw [hs, Side.sign] at hx_sign; linarith
  -- Connectedness of `Iio 0` and `Ioi 0` makes every `x < 0` (resp. `0 < x`) hit the SAME pocket!
  have hsame_ray : ∀ (S : Set ℝ) (x₀ : ℝ) (p₀ : Pocket),
      IsPreconnected S → x₀ ∈ S → (∀ x ∈ S, x ≠ 0) →
      p₀.ofChord c → (∃ r₀ > 0, Metric.ball (x₀ : ℂ) r₀ ∩ QuantumZipper.H ⊆ points p₀.dom) →
      ∀ x ∈ S, ∃ r > 0, Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points p₀.dom := by
    intro S x₀ p₀ hS_conn hx₀ hS_ne hp₀ ⟨r₀, hr₀, hr₀_sub⟩
    let U : Set ℝ := {x ∈ S | ∃ r > 0, Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points p₀.dom}
    let V : Set ℝ := {x ∈ S | ∃ (p : Pocket) (r : ℝ), p.ofChord c ∧ points p.dom ≠ points p₀.dom ∧
      0 < r ∧ Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points p.dom}
    have hS_sub : S ⊆ U ∪ V := fun x hx => by
      obtain ⟨p, r, hp, hr, hsub, _, _⟩ := hhalf_at x (hS_ne x hx)
      by_cases heq : points p.dom = points p₀.dom
      · left; exact ⟨hx, r, hr, heq ▸ hsub⟩
      · right; exact ⟨hx, p, r, hp, heq, hr, hsub⟩
    have hU_open : ∃ U' : Set ℝ, IsOpen U' ∧ U = S ∩ U' := by
      refine ⟨{x : ℝ | ∃ r > 0, Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points p₀.dom}, ?_, rfl⟩
      rw [Metric.isOpen_iff]
      rintro x ⟨r, hr, hsub⟩
      refine ⟨r / 2, half_pos hr, fun y hy => ⟨r / 2, half_pos hr, fun z ⟨hzb, hzH⟩ => hsub ⟨?_, hzH⟩⟩⟩
      rw [Metric.mem_ball, dist_eq_norm] at hzb ⊢
      have hyx : |y - x| < r / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hy
      calc ‖z - (x : ℂ)‖ = ‖(z - (y : ℂ)) + ((y : ℂ) - (x : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (y : ℂ)‖ + ‖(y : ℂ) - (x : ℂ)‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := by
            have h2 : ‖(y : ℂ) - (x : ℂ)‖ < r / 2 := by
              rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            linarith
        _ = r := by ring
    have hV_open : ∃ V' : Set ℝ, IsOpen V' ∧ V = S ∩ V' := by
      refine ⟨{x : ℝ | ∃ (p : Pocket) (r : ℝ), p.ofChord c ∧ points p.dom ≠ points p₀.dom ∧
        0 < r ∧ Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points p.dom}, ?_, rfl⟩
      rw [Metric.isOpen_iff]
      rintro x ⟨p, r, hp, hne, hr, hsub⟩
      refine ⟨r / 2, half_pos hr, fun y hy => ⟨p, r / 2, hp, hne, half_pos hr, fun z ⟨hzb, hzH⟩ => hsub ⟨?_, hzH⟩⟩⟩
      rw [Metric.mem_ball, dist_eq_norm] at hzb ⊢
      have hyx : |y - x| < r / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hy
      calc ‖z - (x : ℂ)‖ = ‖(z - (y : ℂ)) + ((y : ℂ) - (x : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (y : ℂ)‖ + ‖(y : ℂ) - (x : ℂ)‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := by
            have h2 : ‖(y : ℂ) - (x : ℂ)‖ < r / 2 := by
              rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            linarith
        _ = r := by ring
    have hdisj_UV : Disjoint U V := by
      refine Set.disjoint_left.2 fun x ⟨_, r₁, hr₁, hsub₁⟩ ⟨_, p, r₂, hp, hne, hr₂, hsub₂⟩ => ?_
      let ε := min r₁ r₂ / 2
      have hε : 0 < ε := half_pos (lt_min hr₁ hr₂)
      let z : ℂ := (x : ℂ) + (ε : ℂ) * Complex.I
      have hzH : z ∈ QuantumZipper.H := by change 0 < z.im; simp [z, hε]
      have hz1 : z ∈ points p₀.dom := hsub₁ ⟨by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        exact (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _), hzH⟩
      have hz2 : z ∈ points p.dom := hsub₂ ⟨by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        exact (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _), hzH⟩
      -- Two `IsComp` sets intersecting must be equal!
      have hunion_conn := (isComp_preconn_dom hp.2.2.2.1).union' ⟨z, hz2, hz1⟩
        (isComp_preconn_dom hp₀.2.2.2.1)
      have hunion_sub := union_subset (isComp_sub_dom hp.2.2.2.1) (isComp_sub_dom hp₀.2.2.2.1)
      have h1 : points p.dom = points p.dom ∪ points p₀.dom := subset_union_left.antisymm
        (isComp_max_dom hp.2.2.2.1 hunion_conn hunion_sub ⟨z, hz2, Or.inl hz2⟩)
      have h2 : points p₀.dom = points p.dom ∪ points p₀.dom := subset_union_right.antisymm
        (isComp_max_dom hp₀.2.2.2.1 hunion_conn hunion_sub ⟨z, hz1, Or.inr hz1⟩)
      exact hne (h1.trans h2.symm)
    obtain ⟨U', hU'o, hUeq⟩ := hU_open
    obtain ⟨V', hV'o, hVeq⟩ := hV_open
    have hS_sub' : S ⊆ U' ∪ V' := fun x hx => by
      rcases hS_sub hx with hU | hV
      · left; exact (hUeq ▸ hU).2
      · right; exact (hVeq ▸ hV).2
    have hV_empty : ¬ (S ∩ V').Nonempty := fun hVne => by
      have hUne : (S ∩ U').Nonempty := ⟨x₀, hx₀, by
        have h : x₀ ∈ U := ⟨hx₀, r₀, hr₀, hr₀_sub⟩
        rw [hUeq] at h; exact h.2⟩
      obtain ⟨y, hyS, hyU, hyV⟩ := hS_conn U' V' hU'o hV'o hS_sub' hUne hVne
      exact Set.disjoint_left.1 hdisj_UV (show y ∈ U by rw [hUeq]; exact ⟨hyS, hyU⟩)
        (show y ∈ V by rw [hVeq]; exact ⟨hyS, hyV⟩)
    intro x hx
    rcases hS_sub hx with hU | hV
    · exact hU.2
    · exact (hV_empty ⟨x, hx, (hVeq ▸ hV).2⟩).elim
  obtain ⟨p_L, r_L, hpL, hrL, hsubL, hpL_side, _⟩ := hhalf_at (-1) (by norm_num)
  obtain ⟨p_R, r_R, hpR, hrR, hsubR, _, hpR_side⟩ := hhalf_at 1 (by norm_num)
  refine ⟨hcomps,
    ⟨p_L, hpL, hpL_side (by norm_num), (pocket_ends_and_unbounded hc_half hc_int hpL).2.2,
      hsame_ray (Iio 0) (-1) p_L isPreconnected_Iio (by norm_num) (fun x hx => hx.ne) hpL ⟨r_L, hrL, hsubL⟩⟩,
    ⟨p_R, hpR, hpR_side (by norm_num), (pocket_ends_and_unbounded hc_half hc_int hpR).2.2,
      hsame_ray (Ioi 0) 1 p_R isPreconnected_Ioi (by norm_num) (fun x hx => hx.ne') hpR ⟨r_R, hrR, hsubR⟩⟩⟩

/-! ### 2. Single-slit `retChart` `(w₀, ψ₀)` via `Supp7.exists_retChart` -/

theorem exists_singleSlit_retChart {a : Stage} {s₁ : ℝ≥0} (hs₁ : 0 < s₁)
    (hga : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hsa : a.path.Simple) (hha : halfChord a.path) (hinta : MapsTo a.path.run (Ioo 0 1) half) :
    let A := InteractingSLE.fillH (a.track s₁)
    let gA := ConformalImage.mapOut A
    ∃ (w₀ : ℝ) (ψ₀ : ℂ → ℂ),
      ContinuousOn ψ₀ QuantumZipper.Hbar ∧
      BijOn ψ₀ QuantumZipper.H (QuantumZipper.H \ A) ∧
      (∀ w ∈ QuantumZipper.H, gA (ψ₀ w) = w) ∧
      ψ₀ (w₀ : ℂ) = a.η s₁ ∧
      Tendsto gA (𝓝[QuantumZipper.H \ A] (a.η s₁)) (𝓝 (w₀ : ℂ)) := by
  intro A gA
  have h0a_eta : a.η 0 = 0 := hga.1.1
  have hHa : MapsTo a.η (Icc 0 s₁) QuantumZipper.Hbar := fun t _ => hga.2.1 t (hla ▸ le_top)
  have haH : a.η s₁ ∈ QuantumZipper.H := eta_mem_H_of_pos hga hWa h0a hla hsa hha hinta hs₁
  have hne_a : ∀ t < s₁, a.η t ≠ a.η s₁ := fun t ht heq =>
    ht.ne (eta_injective_of_simple hga hWa h0a hla hsa heq)
  have hpref_eq : Restart.prefixSet (fun _ : ℝ≥0 => (0 : ℂ)) 0 a.η s₁ = a.track s₁ := by
    ext z; simp only [Restart.prefixSet, Stage.track, mem_union, mem_image, mem_Icc]
    constructor
    · rintro (⟨_, _, rfl⟩ | h)
      · exact ⟨0, ⟨le_rfl, zero_le⟩, h0a_eta⟩
      · exact h
    · exact Or.inr
  have hdom_eq : activeDomain (fun _ : ℝ≥0 => (0 : ℂ)) 0 a.η s₁ = QuantumZipper.H \ A := by
    rw [InteractingSLE.RLC.G8Det.domain_eq continuous_const (N4_3Start.eta_continuous hga) 0 s₁]
    show QuantumZipper.H \ InteractingSLE.fillH (Restart.prefixSet (fun _ : ℝ≥0 => (0 : ℂ)) 0 a.η s₁) = _
    rw [hpref_eq]
  have hcl_tip : a.η s₁ ∈ closure (activeDomain (fun _ : ℝ≥0 => (0 : ℂ)) 0 a.η s₁) := by
    rw [hdom_eq]
    refine mem_closure_of_tendsto ((N4_3Start.eta_continuous hga).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi s₁))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact tail_subset_compl_fillH hga hWa h0a hla hsa hha hinta t ht
  have hnot0 : a.η s₁ ∉ (fun _ : ℝ≥0 => (0 : ℂ)) '' Icc 0 0 := by
    rintro ⟨_, _, heq⟩
    have him : 0 < (a.η s₁).im := haH
    rw [← heq, Complex.zero_im] at him; exact lt_irrefl 0 him
  obtain ⟨w₀, hw₀_lim', hcharts⟩ := Supp7.exists_retChart
    (continuous_const.continuousOn) (N4_3Start.eta_continuous hga).continuousOn
    (fun _ _ => by change (0 : ℝ) ≤ (0 : ℂ).im; simp) hHa (by simp) (by rw [h0a_eta]; simp)
    haH hnot0 hne_a hcl_tip
  have hw₀_lim : Tendsto gA (𝓝[QuantumZipper.H \ A] (a.η s₁)) (𝓝 (w₀ : ℂ)) := by
    simpa only [gA, A, hpref_eq, hdom_eq] using hw₀_lim'
  have hA : InteractingSLE.IsHPHull A := N29_3.isHPHull (N4_3Start.eta_continuous hga) h0a_eta s₁
  have hlog := InteractingSLE.Restart.isCanonicalDerivLog_canonDerivLog hA
  let lift : ℂ → ℝ := fun z => (InteractingSLE.Restart.canonDerivLog A z).im
  obtain ⟨ψ₁, hC₁⟩ := hcharts lift (by rw [hdom_eq]; exact Complex.continuous_im.comp_continuousOn hlog.1.1.continuousOn)
    fun z hz => by
      rw [hdom_eq] at hz
      rw [hpref_eq, deriv_sub_const, ← hlog.1.2 z hz]
      exact InteractingSLE.Restart.exp_eq_norm_mul_exp_im _
  let ψ₀ : ℂ → ℂ := fun w => ψ₁ (w - (w₀ : ℂ))
  have hsubH : ∀ w ∈ QuantumZipper.H, w - (w₀ : ℂ) ∈ QuantumZipper.H := fun w hw =>
    Restart.sub_ofReal_mem_H hw w₀
  refine ⟨w₀, ψ₀, ?_, ?_, ?_, ?_, hw₀_lim⟩
  · exact hC₁.continuousOn_inv.comp (continuous_id.sub continuous_const).continuousOn fun w hw => by
      change 0 ≤ (w - (w₀ : ℂ)).im; change 0 ≤ w.im at hw; simpa using hw
  · rw [← hdom_eq]
    refine ⟨fun w hw => (hC₁.bijOn (by rw [h0a_eta]; simp)).mapsTo (hsubH w hw),
      fun w₁ hw₁ w₂ hw₂ heq => sub_left_injective ((hC₁.bijOn (by rw [h0a_eta]; simp)).injOn (hsubH w₁ hw₁) (hsubH w₂ hw₂) heq),
      fun z hz => ?_⟩
    obtain ⟨w, hw, hwz⟩ := (hC₁.bijOn (by rw [h0a_eta]; simp)).surjOn hz
    exact ⟨w + (w₀ : ℂ), by
      have h0 : 0 < w.im := hw
      change 0 < (w + (w₀ : ℂ)).im; simpa using h0, by simp [ψ₀, hwz]⟩
  · intro w hw
    have h1 := hC₁.fwd_inv (w - (w₀ : ℂ)) (hsubH w hw)
    rw [hpref_eq] at h1
    exact sub_left_injective h1
  · simp only [ψ₀, sub_self]; exact hC₁.inv_zero (by rw [h0a_eta]; simp)

/-! ### 3. Automatic `bv` tip identification (`huL_bv`, `huR_bv`) -/

theorem bv_eq_tip_of_free_and_lim {A B : Set ℂ}
    (hA : InteractingSLE.IsHPHull A) (hB : InteractingSLE.IsHPHull B) (hAB : A ⊆ B)
    {w₀ u₀ : ℝ} {z₀ : ℂ} {ψ : ℂ → ℂ}
    (hψ_maps : MapsTo ψ QuantumZipper.H (QuantumZipper.H \ B))
    (hgB_ψ : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut B (ψ w) = w)
    (hψ_lim : Tendsto ψ (𝓝[QuantumZipper.H] (u₀ : ℂ)) (𝓝 z₀))
    (hgA_lim : Tendsto (ConformalImage.mapOut A) (𝓝[QuantumZipper.H \ A] z₀) (𝓝 (w₀ : ℂ)))
    (hfree : ∃ ρ > 0, Disjoint (Metric.ball (w₀ : ℂ) ρ) (ConformalImage.mapOut A '' (B \ A))) :
    N29_3R.bv (ConformalImage.mapOut (ConformalImage.mapOut A '' (B \ A))) w₀ = (u₀ : ℂ) := by
  let gA := ConformalImage.mapOut A
  let gB := ConformalImage.mapOut B
  let E := gA '' (B \ A)
  let gE := ConformalImage.mapOut E
  obtain ⟨hE, hcomp⟩ := mapOut_comp_of_hull_subset hA hB hAB
  have hgA := ConformalImage.isMapOut_mapOut hA
  have hgE := ConformalImage.isMapOut_mapOut hE
  obtain ⟨ρ, hρ, hd⟩ := hfree
  obtain ⟨G, hGd, hGg, -, hGw₀, -, -, -, -, -⟩ :=
    ConformalImageFull.IsMapOut.exists_reflection_full hE hgE hρ hd
  have hbv_eq : N29_3R.bv gE w₀ = G (w₀ : ℂ) := by rw [N29_3R.bv, hGw₀]
  have hgE_tend : Tendsto gE (𝓝[QuantumZipper.H] (w₀ : ℂ)) (𝓝 (N29_3R.bv gE w₀)) := by
    rw [hbv_eq]
    have hGc : Tendsto G (𝓝[QuantumZipper.H] (w₀ : ℂ)) (𝓝 (G (w₀ : ℂ))) :=
      (hGd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hρ)))).tendsto.mono_left
        nhdsWithin_le_nhds
    refine hGc.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hρ))),
      self_mem_nhdsWithin] with w hwb hwH
    exact hGg ⟨hwb, hwH⟩
  have hψ_in_A : Tendsto ψ (𝓝[QuantumZipper.H] (u₀ : ℂ)) (𝓝[QuantumZipper.H \ A] z₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hψ_lim, eventually_mem_nhdsWithin.mono fun w hw =>
      ⟨(hψ_maps hw).1, fun h => (hψ_maps hw).2 (hAB h)⟩⟩
  have hgAψ_tend : Tendsto (fun w => gA (ψ w)) (𝓝[QuantumZipper.H] (u₀ : ℂ)) (𝓝[QuantumZipper.H] (w₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hgA_lim.comp hψ_in_A, eventually_mem_nhdsWithin.mono fun w hw =>
      hgA.1.2.mapsTo ⟨(hψ_maps hw).1, fun h => (hψ_maps hw).2 (hAB h)⟩⟩
  have hl1 : Tendsto (fun w => gE (gA (ψ w))) (𝓝[QuantumZipper.H] (u₀ : ℂ)) (𝓝 (N29_3R.bv gE w₀)) :=
    hgE_tend.comp hgAψ_tend
  have hl2 : Tendsto (fun w => gE (gA (ψ w))) (𝓝[QuantumZipper.H] (u₀ : ℂ)) (𝓝 (u₀ : ℂ)) := by
    refine (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ((hcomp (hψ_maps hw)).symm.trans (hgB_ψ w hw)).symm
  haveI : (𝓝[QuantumZipper.H] (u₀ : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot u₀
  exact tendsto_nhds_unique hl1 hl2

/-! ### 4. Zero-extra-data two-slit geometry from `Pasted` + `ActiveCapSep` -/

/-- **Zero-extra-data two-slit geometry**: takes ONLY `(S_L, S_R)` simple interior generated
with `Pasted S_L.path S_R.path .right`, `Pasted S_R.path S_L.path .left`, `ActiveCapSep S_L S_R t_L t_R`,
and `pt (S_R.η s_R) ∉ S_L.path.trace` (all holding on the positive-probability cut event of `P_ref`),
and produces `(u_L, u_R, ψ, w_L, w_R)` with **`u_L < u_R`** AND simultaneous zero-winding
`R16.IsRealBoundaryConformal` transitions at BOTH `x_min` and `x_max`! -/
theorem twoSlit_order_and_zero_winding_of_pasted
    {S_L S_R : Stage} {t_L t_R : ℚ} {x_min x_max : ℝ} (hxmin : x_min < x_max)
    (hgaL : S_L.generated) (hWL : Continuous S_L.W) (h0L : S_L.W 0 = 0) (hlL : S_L.life = ⊤)
    (hsaL : S_L.path.Simple) (hhL : halfChord S_L.path) (hintL : MapsTo S_L.path.run (Ioo 0 1) half)
    (hgaR : S_R.generated) (hWR : Continuous S_R.W) (h0R : S_R.W 0 = 0) (hlR : S_R.life = ⊤)
    (hsaR : S_R.path.Simple) (hhR : halfChord S_R.path) (hintR : MapsTo S_R.path.run (Ioo 0 1) half)
    (hLR : Pasted S_L.path S_R.path .right) (hRL : Pasted S_R.path S_L.path .left)
    (hsep : ActiveCapSep S_L S_R t_L t_R)
    (hzR_off_L : pt (S_R.η (t_R : ℝ).toNNReal) ∉ S_L.path.trace) :
    let s_L := (t_L : ℝ).toNNReal
    let s_R := (t_R : ℝ).toNNReal
    let A_L := InteractingSLE.fillH (S_L.track s_L)
    let A_R := InteractingSLE.fillH (S_R.track s_R)
    let B := InteractingSLE.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
    ∃ (u_L u_R w_L w_R : ℝ) (ψ : ℂ → ℂ),
      u_L < u_R ∧
      ContinuousOn ψ QuantumZipper.Hbar ∧
      BijOn ψ QuantumZipper.H (QuantumZipper.H \ B) ∧
      (∀ w ∈ QuantumZipper.H, ConformalImage.mapOut B (ψ w) = w) ∧
      ψ (u_L : ℂ) = S_L.η s_L ∧ ψ (u_R : ℂ) = S_R.η s_R ∧
      let a_aff := (u_R - u_L) / (x_max - x_min)
      let b_aff := u_L - a_aff * x_min
      let f₀ : ℂ → ℂ := fun z => ψ ((a_aff : ℂ) * z + (b_aff : ℂ))
      ∃ δ > 0,
        (∃ τL_ext : ℂ → ℂ, EqOn τL_ext (fun z => ConformalImage.mapOut A_L (f₀ z) - (w_L : ℂ)) QuantumZipper.H ∧
          R16.IsRealBoundaryConformal τL_ext x_min δ ∧ τL_ext (x_min : ℂ) = 0) ∧
        (∀ t ∈ Ioo (x_min - δ) (x_min + δ),
          Tendsto (fun z => (InteractingSLE.Restart.canonDerivLog A_L (f₀ z)).im - (InteractingSLE.Restart.canonDerivLog B (f₀ z)).im)
            (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) ∧
        (∃ τR_ext : ℂ → ℂ, EqOn τR_ext (fun z => ConformalImage.mapOut A_R (f₀ z) - (w_R : ℂ)) QuantumZipper.H ∧
          R16.IsRealBoundaryConformal τR_ext x_max δ ∧ τR_ext (x_max : ℂ) = 0) ∧
        (∀ t ∈ Ioo (x_max - δ) (x_max + δ),
          Tendsto (fun z => (InteractingSLE.Restart.canonDerivLog A_R (f₀ z)).im - (InteractingSLE.Restart.canonDerivLog B (f₀ z)).im)
            (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) := by
  intro s_L s_R A_L A_R B
  have hsL_pos : 0 < s_L := Real.toNNReal_pos.2 hsep.1
  have hsR_pos : 0 < s_R := Real.toNNReal_pos.2 hsep.2.1
  have h0L_eta : S_L.η 0 = 0 := hgaL.1.1
  have h0R_eta : S_R.η 0 = 0 := hgaR.1.1
  have hAL : InteractingSLE.IsHPHull A_L := N29_3.isHPHull (N4_3Start.eta_continuous hgaL) h0L_eta s_L
  have hAR : InteractingSLE.IsHPHull A_R := N29_3.isHPHull (N4_3Start.eta_continuous hgaR) h0R_eta s_R
  have hB : InteractingSLE.IsHPHull B := InteractingSLE.RLC.G8Det.isHPHull_jointHull (N4_3Start.eta_continuous hgaL) (N4_3Start.eta_continuous hgaR) h0L_eta h0R_eta s_L s_R
  have hALB : A_L ⊆ B := InteractingSLE.fillH_mono (fun z hz => Or.inl hz)
  have hARB : A_R ⊆ B := InteractingSLE.fillH_mono (fun z hz => Or.inr hz)
  -- 1. Two-slit chart `(u_L, u_R, ψ)` from `exists_twoSlit_retChart_both`:
  obtain ⟨u_L, u_R, ψ, _, _, _, _, hψ_cont, hψ_bij', hgB_ψ, _, _, hψ_uL, hψ_uR, _, _⟩ :=
    exists_twoSlit_retChart_both hgaL hWL h0L hlL hgaR hWR h0R hlR hsaL hsaR hsep
  have hdomB : activeDomain S_L.η s_L S_R.η s_R = QuantumZipper.H \ B :=
    InteractingSLE.RLC.G8Det.domain_eq (N4_3Start.eta_continuous hgaL) (N4_3Start.eta_continuous hgaR) s_L s_R
  have hψ_bij : BijOn ψ QuantumZipper.H (QuantumZipper.H \ B) := hdomB ▸ hψ_bij'
  have hψ_lim_L : Tendsto ψ (𝓝[QuantumZipper.H] (u_L : ℂ)) (𝓝 (S_L.η s_L)) := by
    rw [← hψ_uL]
    exact (hψ_cont (u_L : ℂ) (by change 0 ≤ ((u_L : ℂ)).im; simp)).mono QuantumZipper.H_subset_Hbar
  have hψ_lim_R : Tendsto ψ (𝓝[QuantumZipper.H] (u_R : ℂ)) (𝓝 (S_R.η s_R)) := by
    rw [← hψ_uR]
    exact (hψ_cont (u_R : ℂ) (by change 0 ≤ ((u_R : ℂ)).im; simp)).mono QuantumZipper.H_subset_Hbar
  -- 2. Single-slit charts `(w_L, ψ_L)` and `(w_R, ψ_R)`:
  obtain ⟨w_L, ψ_L, hψL_cont, hψL_bij, hgL_ψL, hψL_tip, hgL_lim⟩ :=
    exists_singleSlit_retChart hsL_pos hgaL hWL h0L hlL hsaL hhL hintL
  obtain ⟨w_R, ψ_R, hψR_cont, hψR_bij, hgR_ψR, hψR_tip, hgR_lim⟩ :=
    exists_singleSlit_retChart hsR_pos hgaR hWR h0R hlR hsaR hhR hintR
  -- 3. Side pockets `p_L` (left of `S_L`) and `p_R` (right of `S_R`):
  obtain ⟨hcomps_L, ⟨p_L, hpL, hpL_s, hpL_unb, hpL_far⟩, _⟩ :=
    exists_side_pockets_of_simple_interior hsaL hhL hintL
  obtain ⟨hcomps_R, _, ⟨p_R, hpR, hpR_s, hpR_unb, hpR_far⟩⟩ :=
    exists_side_pockets_of_simple_interior hsaR hhR hintR
  have hUL_disjR : Disjoint (points p_L.dom) (S_R.track s_R) := by
    have hd := N5_3.pasted_avoids_opposite hLR hpL (by rw [hpL_s]; decide)
    refine Set.disjoint_left.2 fun z hzU hzt => ?_
    obtain ⟨t, -, rfl⟩ := hzt
    have htr : pt (S_R.η t) ∈ S_R.path.trace :=
      ⟨StrongMarkov.cl S_R t, StrongMarkov.cl_mem S_R t,
        run_cl_eq_pt_eta_alive hgaR hWR h0R (hlR ▸ ENNReal.zero_lt_top) (hlR ▸ ENNReal.coe_lt_top)⟩
    exact Set.disjoint_left.1 hd htr ⟨_, hzU, rfl⟩
  have hUR_disjL : Disjoint (points p_R.dom) (S_L.track s_L) := by
    have hd := N5_3.pasted_avoids_opposite hRL hpR (by rw [hpR_s]; decide)
    refine Set.disjoint_left.2 fun z hzU hzt => ?_
    obtain ⟨t, -, rfl⟩ := hzt
    have htr : pt (S_L.η t) ∈ S_L.path.trace :=
      ⟨StrongMarkov.cl S_L t, StrongMarkov.cl_mem S_L t,
        run_cl_eq_pt_eta_alive hgaL hWL h0L (hlL ▸ ENNReal.zero_lt_top) (hlL ▸ ENNReal.coe_lt_top)⟩
    exact Set.disjoint_left.1 hd htr ⟨_, hzU, rfl⟩
  -- Open `V_R := (closure (points p_L.dom))ᶜ` contains `S_R.η s_R` and is disjoint from `points p_L.dom`!
  let V_R : Set ℂ := (closure (points p_L.dom))ᶜ
  have hVR_mem : S_R.η s_R ∈ V_R := by
    intro hcl
    have hcl_sph : pt (S_R.η s_R) ∈ closure (onSphere p_L.dom) := by
      have h1 : pt '' closure (points p_L.dom) ⊆ closure (onSphere p_L.dom) :=
        image_closure_subset_closure_image OnePoint.continuous_coe
      exact h1 ⟨S_R.η s_R, hcl, rfl⟩
    have hmem_on : pt (S_R.η s_R) ∈ onSphere p_L.dom :=
      N6_6Region.dom_closed hpL ⟨hcl_sph, ⟨S_R.η s_R, hsep.2.2.2.1, rfl⟩, hzR_off_L⟩
    obtain ⟨w, hw, hweq⟩ := hmem_on
    exact Set.disjoint_left.1 hUL_disjR ((OnePoint.coe_injective hweq) ▸ hw) ⟨s_R, ⟨zero_le, le_rfl⟩, rfl⟩
  have hdisj_UV : Disjoint (points p_L.dom) V_R :=
    Set.disjoint_left.2 fun z hz hnot => hnot (subset_closure hz)
  have hUL_far : ∀ R : ℝ, ∃ x_far r_far : ℝ, (1 : ℝ) * x_far < -R ∧ 0 < r_far ∧
      Metric.ball (x_far : ℂ) r_far ∩ QuantumZipper.H ⊆ points p_L.dom := fun R => by
    let x := -(max R 0 + 1)
    obtain ⟨r, hr, hsub⟩ := hpL_far x (by linarith [le_max_right R 0])
    exact ⟨x, r, by dsimp [x]; linarith [le_max_left R 0], hr, hsub⟩
  have hUR_far : ∀ R : ℝ, ∃ x_far r_far : ℝ, (-1 : ℝ) * x_far < -R ∧ 0 < r_far ∧
      Metric.ball (x_far : ℂ) r_far ∩ QuantumZipper.H ⊆ points p_R.dom := fun R => by
    let x := max R 0 + 1
    obtain ⟨r, hr, hsub⟩ := hpR_far x (by linarith [le_max_right R 0])
    exact ⟨x, r, by dsimp [x]; linarith [le_max_left R 0], hr, hsub⟩
  -- 4. Automatic `huL_bv` and `huR_bv` from local freedom at `w_L, w_R`!
  have htrL := fillH_track_and_tail_iff (s₁ := s_L) hgaL hWL h0L hlL hhL.2.1 hcomps_L
  have htrR := fillH_track_and_tail_iff (s₁ := s_R) hgaR hWR h0R hlR hhR.2.1 hcomps_R
  have htailL_in := tail_subset_compl_fillH (s₁ := s_L) hgaL hWL h0L hlL hsaL hhL hintL
  have htailR_in := tail_subset_compl_fillH (s₁ := s_R) hgaR hWR h0R hlR hsaR hhR hintR
  have hUL_sub_B : points p_L.dom ⊆ QuantumZipper.H \ B := by
    refine open_unbounded_side_subset_activeDomain (N4_3Start.eta_continuous hgaL) (N4_3Start.eta_continuous hgaR) (isComp_preconn_dom hpL.2.2.2.1) hpL_unb
      ((isComp_sub_dom hpL.2.2.2.1).trans diff_subset) ?_ hUL_disjR
    exact Set.disjoint_left.2 fun z hzU hztr =>
      ((isComp_sub_dom hpL.2.2.2.1) hzU).2 (htrL.1 (IGBlueprint.Lib.N27_4.inter_subset_fillH ⟨((isComp_sub_dom hpL.2.2.2.1) hzU).1, hztr⟩))
  have hUR_sub_B : points p_R.dom ⊆ QuantumZipper.H \ B := by
    show points p_R.dom ⊆ QuantumZipper.H \ InteractingSLE.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
    rw [fillH_prefixSet_comm S_L.η S_R.η s_L s_R]
    refine open_unbounded_side_subset_activeDomain (N4_3Start.eta_continuous hgaR) (N4_3Start.eta_continuous hgaL) (isComp_preconn_dom hpR.2.2.2.1) hpR_unb
      ((isComp_sub_dom hpR.2.2.2.1).trans diff_subset) ?_ hUR_disjL
    exact Set.disjoint_left.2 fun z hzU hztr =>
      ((isComp_sub_dom hpR.2.2.2.1) hzU).2 (htrR.1 (IGBlueprint.Lib.N27_4.inter_subset_fillH ⟨((isComp_sub_dom hpR.2.2.2.1) hzU).1, hztr⟩))
  obtain ⟨δL0, _, U_sideL0, hδL0, _, _, _, hUsL0_o, hUsL0_sub, hUsL0_coll⟩ :=
    exists_side_collar_union_tip (σ := (1 : ℝ)) (Or.inl rfl) (N4_3Start.eta_continuous hgaL) (N4_3Start.eta_continuous hgaR) hAL hB hALB
      hψL_cont hψL_bij hgL_ψL hψL_tip hsep.2.2.2.2.1 p_L.dom.isOpen (isComp_preconn_dom hpL.2.2.2.1) hpL_unb hUL_sub_B
      (pocket_ray_halfDisk_collar (σ := (1 : ℝ)) (Or.inl rfl) hAL hpL.2.2.2.1 htrL
        (fun y hy => notMem_closure_mapped_tail hgaL hWL h0L hlL hsaL hhL hAL hgL_lim htailL_in (by linarith))
        (exists_far_point_in_pocket_image (σ := (1 : ℝ)) (Or.inl rfl) hAL hUL_far))
  have huL_bv : N29_3R.bv (ConformalImage.mapOut (ConformalImage.mapOut A_L '' (B \ A_L))) w_L = (u_L : ℂ) :=
    bv_eq_tip_of_free_and_lim hAL hB hALB hψ_bij.mapsTo hgB_ψ hψ_lim_L hgL_lim
      (free_ray_of_open_unbounded_side hAL hB hALB hUsL0_o hUsL0_sub (half_pos hδL0) (Or.inl rfl) hUsL0_coll
        w_L (by linarith))
  have hcomm_B : B = InteractingSLE.fillH (Restart.prefixSet S_R.η s_R S_L.η s_L) :=
    fillH_prefixSet_comm S_L.η S_R.η s_L s_R
  obtain ⟨δR0, _, U_sideR0, hδR0, _, _, _, hUsR0_o, hUsR0_sub', hUsR0_coll⟩ :=
    exists_side_collar_union_tip (σ := (-1 : ℝ)) (Or.inr rfl) (N4_3Start.eta_continuous hgaR) (N4_3Start.eta_continuous hgaL) hAR
      (hcomm_B ▸ hB) (hcomm_B ▸ hARB)
      hψR_cont hψR_bij hgR_ψR hψR_tip hsep.2.2.2.2.2.1 p_R.dom.isOpen (isComp_preconn_dom hpR.2.2.2.1) hpR_unb
      (hcomm_B ▸ hUR_sub_B)
      (pocket_ray_halfDisk_collar (σ := (-1 : ℝ)) (Or.inr rfl) hAR hpR.2.2.2.1 htrR
        (fun y hy => notMem_closure_mapped_tail hgaR hWR h0R hlR hsaR hhR hAR hgR_lim htailR_in (by linarith))
        (exists_far_point_in_pocket_image (σ := (-1 : ℝ)) (Or.inr rfl) hAR hUR_far))
  have huR_bv : N29_3R.bv (ConformalImage.mapOut (ConformalImage.mapOut A_R '' (B \ A_R))) w_R = (u_R : ℂ) :=
    bv_eq_tip_of_free_and_lim hAR hB hARB hψ_bij.mapsTo hgB_ψ hψ_lim_R hgR_lim
      (free_ray_of_open_unbounded_side hAR hB hARB hUsR0_o (hcomm_B.symm ▸ hUsR0_sub')
        (half_pos hδR0) (Or.inr rfl) hUsR0_coll w_R (by linarith))
  -- 5. Invoke `twoSlit_order_and_zero_winding` (Part 44)!
  obtain ⟨hu_lt, hcoll⟩ := twoSlit_order_and_zero_winding hxmin
    hgaL hWL h0L hlL hsaL hhL hintL hgaR hWR h0R hlR hsaR hhR hintR hsep
    hψ_bij.mapsTo hgB_ψ hψ_lim_R
    hψL_cont hψL_bij hgL_ψL hψL_tip hgL_lim
    hψR_cont hψR_bij hgR_ψR hψR_tip hgR_lim
    huL_bv huR_bv
    p_L.dom.isOpen hpL.2.2.2.1 hpL_unb hUL_disjR hUL_far
    isClosed_closure.isOpen_compl hVR_mem hdisj_UV
    p_R.dom.isOpen hpR.2.2.2.1 hpR_unb hUR_disjL hUR_far
    hcomps_L hcomps_R
  exact ⟨u_L, u_R, w_L, w_R, ψ, hu_lt, hψ_cont, hψ_bij, hgB_ψ, hψ_uL, hψ_uR, hcoll⟩

end IGBlueprint.Lib.N27_4
