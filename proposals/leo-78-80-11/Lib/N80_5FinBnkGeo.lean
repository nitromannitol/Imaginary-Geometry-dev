import IGBlueprint.Lib.N80_5FinBnkHp
import IGBlueprint.Lib.N80_5FinFixTw
import IGBlueprint.Lib.N79_1LwcMen
import IGBlueprint.Lib.N78_OlfFinMap
import IGBlueprint.Lib.N80_3FinGrwRay
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N80_2FinMeanB

/-!
# Bank lemma, file 3: the maps of a cut whose stub is carried by a ray

`ray_match`: a generated ray and a ray given up to `T` with one prefix have one path and one driver up to turns.
`ext_logs`: the two logarithms of `chartTerm` (normalized at infinity) are those of the reciprocal chart in the disk (normalized at 0).
`turn_right`: `diskTurn` is the canonical argument of `diskLift`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.Lib.N80_5FinBnk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_2 (strip isOpen_strip convex_strip neBot_left ringSet logMap)
open IGBlueprint.Lib.N79_1PosSta (E map_facts turn_facts)
open IGBlueprint.Lib.N80_3Fin.Grw (bare bare_gen bare_reg)

/-- A generated ray and a ray given up to `T`, with one prefix. -/
theorem ray_match {g e : PlaneRay} {T : ℝ} (hg : g.generated) (hgeo : e.geometricTo T) (hs : g.prefixTo T = e.prefixTo T) :
    EqOn g.η e.η (Iic T) ∧ ∃ n : ℤ, ∀ t ≤ T, g.U t = e.U t + n * fullTurn := by
  set f : PlaneRay := bare (e.absolute T) with hf
  have ha := N30_1PastGeometry.geometricTo_absolute hgeo le_rfl
  have hfg : f.geometricTo T := by
    obtain ⟨h1, h2, h3, h4⟩ := ha
    exact ⟨h1, h2, h3, fun s hs => ⟨⟨le_rfl, Real.two_pi_pos.le⟩, (h4 s hs).2.1, (h4 s hs).2.2.1, (h4 s hs).2.2.2⟩⟩
  have cm : ∀ {X : Type} [TopologicalSpace X] {φ : ℝ → X}, ContinuousOn φ (Iic T) → Continuous (φ ∘ min T) := fun {X} _ {φ} hφ =>
    hφ.comp_continuous (continuous_const.min continuous_id) fun x => min_le_left T x
  have hreg : f ∈ N22_1.PrefixRegular :=
    N22_1.prefixRegular_of_cont ⟨⟨cm hgeo.2.1, cm hgeo.2.2.1⟩, continuous_const⟩ ha.1
  have hpre : (bare g).prefixTo T = f.prefixTo T := by
    have h1 : f.prefixTo T = e.prefixTo T := N27_1.StopAgree.prefixTo_absolute (e := e) le_rfl
    rw [h1]; exact hs
  have h2 := (N27_1.StoppedRead.eq_of_prefixTo_to (bare_gen hg T) hfg (bare_reg hg) hreg hpre).2
  have h3 : EqOn g.η e.η (Iic T) := fun t ht => (h2 ht).trans (N27_1.StopAgree.absolute_eta_of_le ht)
  exact ⟨h3, N27_1.StoppedRead.U_shift_of_prefix_to (hg T) hgeo h3⟩

/-- A continuous function with `exp = 1` on a preconnected set is constant. -/
theorem const_exp {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℂ} (hf : ContinuousOn f S)
    (h1 : ∀ x ∈ S, exp (f x) = 1) : ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  intro x hx y hy
  have h3 : ∀ z ∈ S, ∃ k : ℤ, (f z).im = k * (2 * π) := fun z hz => by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 z hz); exact ⟨n, by rw [hn]; simp⟩
  have h5 : ∀ z ∈ S, (f z).re = 0 := fun z hz => by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 z hz); rw [hn]; simp
  exact Complex.ext ((h5 x hx).trans (h5 y hy).symm) (const_of_two_pi' hS (continuous_im.comp_continuousOn hf) h3 x hx y hy)

section Ext

open IGBlueprint.Lib.N21_3

variable {e : PlaneRay} {s : ℝ}

theorem preconn_punc : IsPreconnected (puncDisc : Set ℂ) := by
  have h : (puncDisc : Set ℂ) = exp '' halfL := by
    ext u; constructor
    · rintro ⟨h1, h2⟩
      have h0 : u ≠ 0 := h2
      refine ⟨log u, ?_, exp_log h0⟩
      show (log u).re < 0
      rw [log_re]; exact Real.log_neg (norm_pos_iff.2 h0) (mem_ball_zero_iff.1 h1)
    · rintro ⟨σ, hσ, rfl⟩; exact ⟨exp_mem hσ, exp_ne_zero _⟩
  rw [h]; exact (convex_halfSpace_re_lt 0).isPreconnected.image _ continuous_exp.continuousOn

/-- **The logarithms at infinity, in the disk.** -/
theorem ext_logs (hf : reciprocalDisk (e.trace s) s (e.inv s)) : ∃ l d : ℂ → ℂ,
    DiskLogs (recipChart (e.inv s)) l d (-s) ∧
    (∀ z ∈ e.exterior s, e.extLog s (fun x => x * e.jCoord s x / Real.exp s) z = -s - l (e.jCoord s z)) ∧
    (∀ z ∈ e.exterior s, e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) z = -s - d (e.jCoord s z)) := by
  have h0 := zero_mem_trace e s
  have hexp : (Real.exp s : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hes : exp (-(s : ℂ)) = (Real.exp s : ℂ)⁻¹ := by rw [exp_neg, ofReal_exp]
  obtain ⟨p1, p2, p3⟩ := denQ_props hf
  obtain ⟨q1, q2, q3⟩ := denL_props hf
  obtain ⟨A, A1, A2, A3⟩ := exists_log_ball p1 p2 p3
  obtain ⟨B, B1, B2, B3⟩ := exists_log_ball q1 q2 q3
  have hmaps : MapsTo (e.jCoord s) (e.exterior s) (ball 0 1) := fun x hx => (jCoord_mem hf hx).1
  have hjc := (differentiableOn_jCoord hf).continuousOn
  have hconn : IsPreconnected (e.exterior s) := by
    rw [← exterior_eq hf]; exact preconn_punc.image _ (isConformalBijection_chart hf).1.continuousOn
  have hbig : ∀ᶠ z in cocompact ℂ, z ∈ e.exterior s := by
    have hK := hf.1.1.2.1.1
    have hmem : pole ∈ e.domain s := by rw [← hf.2.1]; exact hf.1.1.2.2.1.mapsTo ⟨0, mem_ball_self one_pos, rfl⟩
    exact OnePoint.tendsto_coe_infty (X := ℂ) |>.mono_left (by rw [coclosedCompact_eq_cocompact]) (hK.mem_nhds hmem)
  -- a logarithm on the exterior which tends to 0 at infinity is the one read in the disk
  have key : ∀ {G C den : ℂ → ℂ}, DifferentiableOn ℂ G (e.exterior s) → Tendsto G (cocompact ℂ) (𝓝 0) → DifferentiableOn ℂ C (ball 0 1) → C 0 = 0 →
      (∀ w ∈ ball (0 : ℂ) 1, exp (C w) = den w) → (∀ z ∈ e.exterior s, exp (G z) = (den (e.jCoord s z))⁻¹) →
      ∀ z ∈ e.exterior s, G z = -C (e.jCoord s z) := by
    intro G C den hG hG0 hC hC0 hCe hGe z hz
    have h1 : ContinuousOn (fun z => G z + C (e.jCoord s z)) (e.exterior s) := hG.continuousOn.add (hC.continuousOn.comp hjc hmaps)
    have h2 := const_exp hconn h1 fun x hx => by
      rw [exp_add, hGe x hx, hCe _ (hmaps hx), inv_mul_cancel₀]
      rw [← hCe _ (hmaps hx)]; exact exp_ne_zero _
    have h3 : Tendsto (fun z => G z + C (e.jCoord s z)) (cocompact ℂ) (𝓝 (0 + C 0)) :=
      hG0.add ((hC.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt.tendsto.comp (tendsto_jCoord hf))
    rw [hC0, add_zero] at h3
    have h4 := tendsto_nhds_unique (h3.congr' (hbig.mono fun x hx => h2 x hx z hz)) tendsto_const_nhds
    linear_combination -h4
  have hinv : ∀ z ∈ e.exterior s, recipChart (e.inv s) (e.jCoord s z) = z⁻¹ := fun z hz => by
    rw [recipChart_eq hf (jCoord_mem hf hz), chart_jCoord hf hz]
  obtain ⟨Q1, Q2, Q3⟩ := extLog_Q_spec hf
  obtain ⟨L1, L2, L3⟩ := extLog_L_spec hf
  have denQ_eq : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → denQ e s u = Real.exp s * (recipChart (e.inv s) u / u) := fun u _ hu => by
    rw [denQ, dslope_of_ne _ hu, slope_def_field, recipChart_zero hf, sub_zero, sub_zero]
  refine ⟨fun v => A v - s, fun v => B v - s, ⟨differentiableOn_recipChart hf h0, injOn_recipChart hf h0, recipChart_zero hf, A1.sub_const _, by simp [A2],
    fun u hu hu0 => ?_, B1.sub_const _, by simp [B2], fun u hu => ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
  · rw [sub_eq_add_neg, exp_add, A3 u hu, hes, denQ_eq u hu hu0]; field_simp
  · rw [sub_eq_add_neg, exp_add, B3 u hu, hes, denL]; field_simp
  · rw [key Q1 Q2 A1 A2 A3 (fun z hz => ?_) z hz]
    · ring
    · have hj := jCoord_mem hf hz
      have hz0 : z ≠ 0 := fun e0 => by
        have := recipChart_ne_zero hf h0 hj
        rw [hinv z hz, e0, inv_zero] at this; exact this rfl
      have hj0 : e.jCoord s z ≠ 0 := hj.2
      rw [Q3 z hz, denQ_eq _ hj.1 hj0, hinv z hz]; field_simp
  · rw [key L1 L2 B1 B2 B3 (fun z hz => ?_) z hz]
    · ring
    · have hj := jCoord_mem hf hz
      have hz0 : z ≠ 0 := fun e0 => by
        have := recipChart_ne_zero hf h0 hj
        rw [hinv z hz, e0, inv_zero] at this; exact this rfl
      -- `ψ (j z) = 1 / z`, so `ψ' (j z) j' z = - 1 / z ^ 2`
      have d1 := ((differentiableOn_recipChart hf h0).differentiableAt (isOpen_ball.mem_nhds hj.1)).hasDerivAt
      have hop : IsOpen (e.exterior s) := hf.1.1.2.1.1.preimage OnePoint.continuous_coe
      have d2 := d1.comp z ((differentiableOn_jCoord hf).differentiableAt (hop.mem_nhds hz)).hasDerivAt
      have d3 := d2.unique ((hasDerivAt_inv hz0).congr_of_eventuallyEq (by filter_upwards [hop.mem_nhds hz] with x hx using hinv x hx))
      have hB : deriv (recipChart (e.inv s)) (e.jCoord s z) ≠ 0 := by
        have := q2 _ hj.1; rw [denL] at this; exact right_ne_zero_of_mul this
      rw [L3 z hz, denL]
      have d4 : z ^ 2 * deriv (e.jCoord s) z = -(deriv (recipChart (e.inv s)) (e.jCoord s z))⁻¹ := by
        rw [eq_neg_iff_add_eq_zero]; field_simp at d3 ⊢; linear_combination d3
      rw [neg_mul, d4, neg_neg, mul_inv]; field_simp

end Ext

variable {J : AnnularCut}

theorem read_E (hJ : J.marked) {w : ℂ} (hw : w ∈ strip J.modulus) : E J w ∈ pt ⁻¹' J.outer.region ∧ J.diskLog w ∈ ball (0 : ℂ) 1 ∧
    localCoord J.outer.diskChart (J.diskLog w) = E J w := by
  have h1 : E J w ∈ pt ⁻¹' J.region := (map_facts hJ).2.2 ▸ mem_image_of_mem _ hw
  have h2 : pt (E J w) = J.logPoint w := by
    have h3 : J.logPoint w ≠ pole := fun h => by
      have h4 := N78_Member.pole_notMem_region J hJ
      have := (N79_2.logMap_props (m := J.modulus) hJ.2.2.2.2.1 (fun h => h4 h.1)).2.2.1 w hw
      have h5 := (N79_2.logMap_props (m := J.modulus) hJ.2.2.2.2.1 (fun h => h4 h.1)).2.1 w hw
      rw [h5] at this
      exact h4 ((show J.logPoint w ∈ J.region from this).1 |> (h ▸ ·))
    exact N78_Member.value_pt_eq h3
  have h3 := (N80_5FinFix.chart_facts hJ.1).2.2.2.2.1 (E J w) h1.1
  have h4 : localCoord (InverseOn J.outer.diskChart disc) (E J w) = J.diskLog w := by
    show value (InverseOn _ _ (pt (E J w))) = value (InverseOn _ _ (pt (value (J.logPoint w))))
    rfl
  rw [h4] at h3
  exact ⟨h1.1, h3.1, h3.2⟩

/-- `diskLift` commutes with one turn, and at the outer edge its derivative has positive limits. -/
theorem disk_turnMap (hJ : J.marked) : TurnMap (strip J.modulus) J.diskLift ∧
    ∀ y : ℝ, ∃ θ : ℝ, 0 < θ ∧ Tendsto (deriv J.diskLift) (𝓝[strip J.modulus] ((J.modulus : ℂ) + y * I)) (𝓝 (θ : ℂ)) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨-, hdn, hld, hle, -, -, -, -, -, het⟩ := Root802.edge_facts J hJ
  set m := J.modulus with hmdef
  have hrm : MapsTo (fun w : ℂ => (m : ℂ) - w) (strip m) (strip m) := fun w hw => by
    show ((m : ℂ) - w).re ∈ Ioo 0 m
    rw [sub_re, ofReal_re]; exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hflip : ∀ (a b : ℂ), a + b = m → Tendsto (fun w : ℂ => (m : ℂ) - w) (𝓝[strip m] a) (𝓝[strip m] b) := fun a b h => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hrm⟩
    have := (show Continuous fun w : ℂ => (m : ℂ) - w by fun_prop).tendsto a
    rw [show (m : ℂ) - a = b by linear_combination -h] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmod (t : ℝ) : Tendsto (fun w => ‖J.diskLog ((m : ℂ) - w)‖) (𝓝[strip m] ((t : ℂ) * I)) (𝓝 1) := by
    have h2 := ((het (-t)).comp (hflip ((t : ℂ) * I) ((m : ℂ) + ((-t : ℝ) : ℂ) * I) (by push_cast; ring))).norm
    rwa [norm_exp_ofReal_mul_I] at h2
  have hinj : ∀ w ∈ strip m, ∀ w' ∈ strip m, J.diskLog (m - w) = J.diskLog (m - w') → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I := fun w hw w' hw' h => by
    obtain ⟨j, hj⟩ := (map_facts hJ).2.1 _ (hrm hw) _ (hrm hw') (by rw [← (read_E hJ (hrm hw)).2.2, ← (read_E hJ (hrm hw')).2.2, h])
    refine ⟨-j, ?_⟩
    push_cast at hj ⊢; linear_combination -hj
  obtain ⟨T, -, hd⟩ := strip_edge hm (G := fun w => J.diskLog (m - w)) (L := fun w => J.diskLift (m - w)) (hld.comp (by fun_prop) hrm)
    (fun w hw => hle _ (hrm hw)) (fun w hw => (hdn _ (hrm hw)).2) (fun w hw => by
      have := (N79_2.stripDisk_periodic m J.map J.outer.diskChart (m - (w + (2 * π : ℝ) * I)))
      rw [show (m : ℂ) - (w + (2 * π : ℝ) * I) + (2 * π : ℝ) * I = m - w by ring] at this
      exact this.symm) hinj hmod
  have e : (fun w => -(fun w => -J.diskLift (m - w)) (m - w)) = J.diskLift := funext fun w => by simp
  refine ⟨e ▸ T.mirror, fun y => ?_⟩
  obtain ⟨θ, hθ, ht⟩ := hd (-y)
  refine ⟨θ, hθ, ?_⟩
  have h1 : (deriv fun w => -J.diskLift (m - w)) = fun w => deriv J.diskLift (m - w) := funext fun w => by
    rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]
  rw [h1] at ht
  have h2 := ht.comp (hflip ((m : ℂ) + y * I) (((0 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) (by push_cast; ring))
  refine h2.congr fun w => ?_
  show deriv J.diskLift (m - (m - w)) = _
  rw [sub_sub_cancel]

/-- **`diskTurn` is the canonical argument.** -/
theorem turn_right (hJ : J.marked) {Λ : ℂ × ℂ → ℂ} (h : Branch (strip J.modulus) J.diskLift Λ) {w : ℂ} (hw : w ∈ strip J.modulus) :
    (Λ (w, w)).im = J.diskTurn w := by
  obtain ⟨T, hd⟩ := disk_turnMap hJ
  obtain ⟨hl, h0⟩ := N79_1Lwc.diskTurn_spec hJ
  have h1 := edge_small T h hd 0
  rw [ofReal_zero, zero_mul, add_zero] at h1
  have h2 := N79_2.const_of_two_pi T.cx.isPreconnected (h := fun w => (Λ (w, w)).im - J.diskTurn w)
    ((continuous_im.comp_continuousOn (h.cont.comp (by fun_prop) fun x hx => ⟨hx, hx⟩)).sub hl.1)
    (fun x hx => N79_2.argOf_sub (N79_2.argOf_of_exp (k := 0) (h.diag x hx) (by simp)) (hl.2 x hx))
  have : (𝓝[strip J.modulus] (J.modulus : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (N78_OlfFin.mem_closure_strip hJ.2.2.2.1 (by rw [ofReal_re]; exact ⟨hJ.2.2.2.1.le, le_rfl⟩))
  have h3 := tendsto_nhds_unique ((h1.sub h0).congr' (eventually_nhdsWithin_of_forall fun x hx => h2 x hx w hw)) tendsto_const_nhds
  simp only [sub_zero] at h3; linarith

end IGBlueprint.Lib.N80_5FinBnk
