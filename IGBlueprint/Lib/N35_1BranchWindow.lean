import IGBlueprint.Lib.N35_1BranchScaled

/-! Node 35.1: the graph of node 28.3 for any pair of exit windows `V`, `O` of a proper domain,
on the exit rays, on the maximal ray, on the entrance rays and on the dilated plane flow line.
(`N35_1BranchPlane` and `N35_1BranchScaled` have it for the levels of the exhaustion; the proofs
of the two plane parts are copied from there.) -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

private theorem chi_two_pos : 0 < chi 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have h : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff h2.ne', hsq]
  unfold chi QuantumZipper.chiC
  rw [h]
  linarith

/-- **The graph of 28.3 on any pair of exit windows**, carried to the plane. -/
theorem branch_window (U : Window) (m : ℂ → ℝ) (hU : properData U m) (V O : Window)
    (hV : exitWindow V U) (hO : exitWindow O U) (hVO : insideCompactly V O) :
    ∃ G : ModField O (Seed.flow 2 0 0).r → Curve, Measurable G ∧
      (∀ n, insideCompactly O (exhauster U n) → ∀ᵐ y ∂maximal (Seed.flow 2 0 0) U m,
        (y.1 n).exitPath V = G (reduceField (Seed.flow 2 0 0).r (restrictField O y.2))) ∧
      (∀ᵐ q ∂entrance (Seed.flow 2 0 0), ∀ (i : ℤ) (g : PlaneField),
        reduceField (Seed.flow 2 0 0).r g = q.2 →
          (liftRay q.1 i).exitPath V =
            G (reduceField (Seed.flow 2 0 0).r (restrictField O g))) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
        (Y : Ω → Ray),
        RaySample (Background.plane (period 2)) (Seed.flow 2 0 0) P z (π/2) h Y →
        ∀ R : ℝ, 0 < R → ∀ᵐ x ∂P, ∀ g : PlaneField,
          reduceField (Seed.flow 2 0 0).r g = reduceField (Seed.flow 2 0 0).r
            (pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => 0)
              (moveField ⊤ z (π/2 * (Seed.flow 2 0 0).σ) (h x))) →
          ∀ k, points (shrink R V) ⊆ points (exhauster ⊤ k) →
            ((Y x k).exitPath (shrink R V)).map (dilation R) =
              G (reduceField (Seed.flow 2 0 0).r (restrictField O g))) := by
  have h283 := n28_3 2 0 0 (by norm_num [flowing]) (by linarith [chi_two_pos])
  set p := Seed.flow 2 0 0 with hpdef
  obtain ⟨hp, -, -, -, h⟩ := h283
  have hex := exhausts_of hU.2.1 hU.2.2.1
  have hVOp : points V ⊆ points O := fun z hz => hVO.2 (subset_closure hz)
  have hOU : O ≤ U := fun z hz => hO.2.2.2 (subset_closure hz)
  obtain ⟨-, G, hG, hae⟩ := (h U m hU).2 V O hV hO hVO
  have hn := n22_1 p U m hp hU
  have hpresO : ExitPrescription p m O (exitJoint p m O U) :=
    Classical.epsilon_spec (hn.1 O hO).1.exists
  have hreg : ∀ᵐ x ∂exitJoint p m O U,
      x.1.stoppedAt O ∧ x.1 ∈ planeCont ∧ Tendsto x.1.η atBot (𝓝 0) := by
    filter_upwards [hpresO.2.1, exit_continuous hpresO] with x hx hc
    exact ⟨hx.1, hc, hx.2.1.1.1⟩
  have hsame : ∀ x : ExitPair U, x.1.stoppedAt O → x.1 ∈ planeCont →
      Tendsto x.1.η atBot (𝓝 0) → (x.1.exitRay V).exitPath V = x.1.exitPath V := by
    intro x hst hc h0
    have hhit : ∃ t, x.1.η t ∉ points V := ⟨_, fun h => hst.1 (hVOp h)⟩
    exact exitPath_exitRay hV.1 subset_rfl hc.1.2 h0 hhit
  have hJ : ∀ᵐ x ∂exitJoint p m O U,
      x.1.exitPath V = G (reduceField p.r (restrictField O x.2)) := by
    have hcons := ((hn.1 V hV).2.2 O hO hVO).1
    have h1 : ∀ᵐ x ∂exitJoint p m O U,
        G (reduceField p.r (restrictField O (exitRestrict V x).2))
          = (exitRestrict V x).1.exitPath V := by
      rw [← hcons.2] at hae
      exact ae_of_ae_map hcons.1 hae
    filter_upwards [h1, hreg] with x hx hr
    exact ((hsame x hr.1 hr.2.1 hr.2.2).symm.trans hx.symm)
  have hmax : ∀ n, insideCompactly O (exhauster U n) → ∀ᵐ y ∂maximal p U m,
      (y.1 n).exitPath V = G (reduceField p.r (restrictField O y.2)) := by
    intro n hOn
    obtain ⟨-, -, hlevel⟩ : Maximal p U m (exhauster U) (maximal p U m) :=
      Classical.epsilon_spec (hn.2.2.1 _ hex).exists
    have hpresn : ExitPrescription p m (exhauster U n) (exitJoint p m (exhauster U n) U) :=
      Classical.epsilon_spec (hn.1 _ (hex.1 n).1).1.exists
    have hcons := ((hn.1 O hO).2.2 (exhauster U n) (hex.1 n).1 hOn).1
    have h1 : ∀ᵐ x ∂exitJoint p m (exhauster U n) U,
        (exitRestrict O x).1.exitPath V
          = G (reduceField p.r (restrictField O (exitRestrict O x).2)) := by
      rw [← hcons.2] at hJ
      exact ae_of_ae_map hcons.1 hJ
    have h2 : ∀ᵐ x ∂exitJoint p m (exhauster U n) U,
        x.1.exitPath V = G (reduceField p.r (restrictField O x.2)) := by
      filter_upwards [h1, hpresn.2.1, exit_continuous hpresn] with x hx hs hc
      have h0 : Tendsto x.1.η atBot (𝓝 0) := hs.2.1.1.1
      have hOE : points O ⊆ points (exhauster U n) := fun z hz => hOn.2 (subset_closure hz)
      have hhit : ∃ t, x.1.η t ∉ points O := ⟨_, fun h => hs.1.1 (hOE h)⟩
      change (x.1.exitRay O).exitPath V = G (reduceField p.r (restrictField O x.2)) at hx
      rw [← hx]
      exact (exitPath_exitRay hV.1 hVOp hc.1.2 h0 hhit).symm
    rw [show exitJoint p m (exhauster U n) U = (maximal p U m).map (fun x => (x.1 n, x.2)) from
      (hlevel n).2.symm] at h2
    exact ae_of_ae_map (hlevel n).1 h2
  have hplaneG : ∀ᵐ q ∂entrance p, ∀ (i : ℤ) (g : PlaneField),
      reduceField p.r g = q.2 → (liftRay q.1 i).exitPath V =
        G (reduceField p.r (restrictField O g)) := by
    have hJc : ∀ᵐ x ∂exitJoint p m O U,
        codeExit V (encodePlane x.1) = G (reduceField p.r (restrictField O x.2)) := by
      filter_upwards [hJ, hreg] with x hx hr
      rw [codeExit_encode V (prefixRegular_of_cont hr.2.1 hr.2.2)]
      exact hx
    clear hJ
    have hJ := hJc
    obtain ⟨A, hAU, hKA, hM⟩ := plane_of_disk p hp U O m hU hO hpresO
    have hOA : O ≤ A := fun z hz => hKA (subset_closure hz)
    have hMm : MeasurableSet {c : PlaneCode × ModField A p.r |
        codeExit V c.1 = G (restrictMod p.r hOA c.2)} :=
      measurableSet_eq_fun ((measurable_codeExit V).comp measurable_fst)
        (hG.comp ((measurable_restrictMod p.r hOA).comp measurable_snd))
    have hres : ∀ (W : Window), A ≤ W → O ≤ W → ∀ g : Fld W,
        restrictMod p.r hOA (reduceField p.r (restrictDist A g))
          = reduceField p.r (restrictField O g) := by
      intro W hAW hOW g
      change reduceField p.r (restrictField O (restrictDist A g))
        = reduceField p.r (restrictField O g)
      rw [restrictField_eq hOA, N25_2.restrictDist_restrictDist hOA hAW, ← restrictField_eq hOW]
    have hplane := hM _ hMm (by
      filter_upwards [hJ] with x hx
      change codeExit V (encodePlane x.1)
        = G (restrictMod p.r hOA (reduceField p.r (restrictDist A x.2)))
      rw [hres U hAU hOU]
      exact hx)
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    filter_upwards [hplane, hgen, entrance_planeCont p hp] with q hq hg hqc i g hgq
    have h1 : codeExit V (encodePlane ((liftRay q.1 i).exitRay O))
        = G (restrictMod p.r hOA (reduceField p.r (restrictDist A g))) := hq i g hgq
    rw [hres ⊤ le_top le_top] at h1
    have hec : liftRay q.1 i ∈ planeCont := liftRay_cont hqc i
    have h0 : Tendsto (liftRay q.1 i).η atBot (𝓝 0) := (hg 0).1
    have hbd : Bornology.IsBounded (points O) := hO.2.2.1.isBounded.subset subset_closure
    have hhit0 : ∃ t, q.1.η t ∉ points O := generated_has_exit hg hO.1 hbd
    have hhit : ∃ t, (liftRay q.1 i).η t ∉ points O := hhit0
    have hreg1 : (liftRay q.1 i).exitRay O ∈ PrefixRegular :=
      prefixRegular_of_cont (N27_5.exitRay_mem_planeCont hec O) (tendsto_absolute h0 _)
    rwa [codeExit_encode V hreg1, exitPath_exitRay hV.1 hVOp hec.1.2 h0 hhit] at h1
  refine ⟨G, hG, hmax, hplaneG, ?_⟩
  intro Ω _ P z h Y hY R hR
  have hp : p.good := PlaneTurn.flow_good (by norm_num [flowing])
  have hex : Exhausts ⊤ (exhauster ⊤) :=
    exhausts_of (U := ⊤) (show IsConnected (univ : Set ℂ) from isConnected_univ) trivial
  obtain ⟨-, -, hY⟩ := hY
  dsimp only at hY
  rw [ite_eq_left (show (Background.plane (period 2)).U = ⊤ from rfl)] at hY
  obtain ⟨e, hlaw, hal⟩ := hY
  have hQ : ∀ᵐ q ∂entrance p, q.1.generated ∧ q.1 ∈ planeCont ∧
      ∀ (j : ℤ) (g : PlaneField),
        reduceField p.r g = (N24_4.rescale p (-Real.log R) q).2 →
          (liftRay (N24_4.rescale p (-Real.log R) q).1 j).exitPath (V) =
            G (reduceField p.r (restrictField (O) g)) := by
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    filter_upwards [hgen, entrance_planeCont p hp,
      (N24_4.stationary hp (-Real.log R)).quasiMeasurePreserving.ae hplaneG] with q h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [← hlaw.2] at hQ
  filter_upwards [ae_of_ae_map hlaw.1 hQ, hal] with x hx ha g hg k hk
  obtain ⟨hgen, hcont, hrs⟩ := hx
  obtain ⟨i, -, hγ⟩ := ha
  set W := V with hW
  set H := moveField ⊤ z (π/2 * p.σ) (h x) with hH
  have hRc : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  -- the field of the rescaled entrance pair
  have hsecond : reduceField p.r g
      = (N24_4.rescale p (-Real.log R) (e x, reduceField p.r H)).2 := by
    rw [hg]
    change _ = reduceField p.r (pullAdd ⊤ (fun u => (Real.exp (-Real.log R) : ℂ)*u)
      (fun _ => -p.b * -Real.log R) (reduceField p.r H).rep)
    have hexp : (Real.exp (-Real.log R) : ℂ) = (R:ℂ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hR, Complex.ofReal_inv]
    have hb : p.b = 0 := rfl
    have hconst : (fun _ : ℂ => -p.b * -Real.log R) = fun _ => (0:ℝ) := by
      funext
      rw [hb]
      ring
    rw [hexp, hconst]
    have hrep : reduceField p.r (reduceField p.r H).rep = reduceField p.r H :=
      N29_7.Canonical.rep_reduce (N21_2.seed_r_pos hp) _
    obtain ⟨a, ha⟩ := (N21_2.reduce_eq_iff.1 hrep)
    generalize (reduceField p.r H).rep = K at ha ⊢
    have hshift := PlaneTurn.pullAdd_shift (U := ⊤) (V := ⊤) (f := fun u => (R:ℂ)⁻¹*u)
      (g := fun _ => (0:ℝ)) (g' := fun _ => (0:ℝ))
      (differentiableOn_id.const_mul _)
      (fun u _ v _ huv => mul_left_cancel₀ (inv_ne_zero hRc) huv) (fun _ _ => trivial)
      continuousOn_const ((a:ℝ)*p.r) 0 (fun _ _ => (sub_zero _).symm) K
    rw [ha, hshift, sub_zero]
    exact N34_3.reduceField_shift_int p.r _ a
  have hview := hrs 0 g hsecond
  change ((e x).viewedAt (-Real.log R)).exitPath W = _ at hview
  -- the exit of the sample from the shrunk window
  have hbd : ∀ (V A : Window), exitWindow V A → Bornology.IsBounded (points V) :=
    fun V A hVA => hVA.2.2.1.isBounded.subset subset_closure
  have h0W : (0:ℂ) ∈ points (shrink R W) := by
    rw [points_shrink]
    change (R:ℂ)*0 ∈ points W
    rw [mul_zero]
    exact hV.1
  have h0t : Tendsto (e x).η atBot (𝓝 0) := (hgen 0).1
  have hitk : ∃ t, (e x).η t ∉ points (exhauster ⊤ k) :=
    generated_has_exit hgen (hex.1 k).1.1 (hbd _ _ (hex.1 k).1)
  have hit : ∃ t, (e x).η t ∉ points (shrink R W) := hitk.imp fun t ht h' => ht (hk h')
  have hreg : e x ∈ PrefixRegular := prefixRegular_of_cont hcont h0t
  have hpath : (Y x k).exitPath (shrink R W) = (e x).exitPath (shrink R W) := by
    rw [hγ]
    change ((liftRay (e x) i).exitRay (exhauster ⊤ k)).exitPath (shrink R W)
      = (liftRay (e x) i).exitPath (shrink R W)
    exact exitPath_exitRay h0W hk (liftRay_cont hcont i).1.2 h0t hitk
  rw [hpath, ← exitPath_viewedAt hreg hR hV.1 hit]
  exact hview

end IGBlueprint.Lib.N35_1
