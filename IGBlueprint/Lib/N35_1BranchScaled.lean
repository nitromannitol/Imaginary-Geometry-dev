import IGBlueprint.Lib.N35_1BranchPlane
import IGBlueprint.Lib.N24_4Stationary
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N29_7Canonical

/-! Node 35.1: the branch of a domain and the flow line of the plane sample, after the scaling
`v ↦ a + R v` of the plane, are one function of the local field. The scaling is the stationarity
of the entrance law (node 24.4). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

/-- The window `W/R`. -/
def shrink (R : ℝ) (W : Window) : Window := win {u | (R:ℂ)*u ∈ points W}

theorem points_shrink (R : ℝ) (W : Window) :
    points (shrink R W) = {u | (R:ℂ)*u ∈ points W} :=
  (W.isOpen.preimage (continuous_const.mul continuous_id)).interior_eq

/-- A bounded window divided by `R` lies in all late windows of the exhaustion of the plane. -/
theorem shrink_subset_exhauster {R : ℝ} (hR : 0 < R) {W : Window}
    (hW : IsCompact (closure (points W))) :
    ∀ᶠ k in atTop, points (shrink R W) ⊆ points (exhauster ⊤ k) := by
  have hex : Exhausts ⊤ (exhauster ⊤) :=
    exhausts_of (U := ⊤) (show IsConnected (univ : Set ℂ) from isConnected_univ) trivial
  have hmono : Monotone fun k => points (exhauster ⊤ k) :=
    monotone_nat_of_le_succ fun k v hv => (hex.1 k).2.2 (subset_closure hv)
  set K : Set ℂ := (fun u => (R:ℂ)⁻¹*u) '' closure (points W) with hK
  have hKc : IsCompact K := hW.image (continuous_const.mul continuous_id)
  have hRc : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hsub : points (shrink R W) ⊆ K := fun u hu => by
    rw [points_shrink] at hu
    exact ⟨(R:ℂ)*u, subset_closure hu, by simp [hRc]⟩
  obtain ⟨k, hk⟩ := hKc.elim_directed_cover (fun k => points (exhauster ⊤ k))
    (fun k => (exhauster ⊤ k).isOpen)
    (by
      rw [show (⋃ k, points (exhauster ⊤ k)) = univ from hex.2]
      exact subset_univ _)
    hmono.directed_le
  exact (eventually_ge_atTop k).mono fun j hj => hsub.trans (hk.trans (hmono hj))

/-- The exit path of the ray viewed at `-log R` is the dilation by `R` of the exit path of the
ray from the window divided by `R`. -/
theorem exitPath_viewedAt {e : PlaneRay} (he : e ∈ PrefixRegular) {R : ℝ} (hR : 0 < R)
    {W : Window} (h0 : 0 ∈ points W) (hit : ∃ t, e.η t ∉ points (shrink R W)) :
    (e.viewedAt (-Real.log R)).exitPath W = (e.exitPath (shrink R W)).map (dilation R) := by
  have hη : ∀ s, (e.viewedAt (-Real.log R)).η s = (R:ℂ) * e.η (s - Real.log R) := by
    intro s
    simp only [PlaneRay.viewedAt, neg_neg, Real.exp_log hR, sub_eq_add_neg]
  set T : Set ℝ := {t | e.η t ∉ points (shrink R W)} with hT
  have hmem : ∀ t, t ∈ T ↔ (R:ℂ)*e.η t ∉ points W := fun t => by
    change e.η t ∉ points (shrink R W) ↔ _
    rw [points_shrink]
    rfl
  have hbdd : BddBelow T := by
    have h : ∀ᶠ t in atBot, t ∉ T := by
      have : Tendsto (fun t => (R:ℂ)*e.η t) atBot (𝓝 0) := by
        simpa using (prefixRegular_tendsto he).const_mul (R:ℂ)
      filter_upwards [this (W.isOpen.mem_nhds h0)] with t ht h
      exact (hmem t).1 h ht
    obtain ⟨b, hb⟩ := eventually_atBot.1 h
    exact ⟨b, fun t ht => le_of_lt (lt_of_not_ge fun hle => hb t hle ht)⟩
  have htime : (e.viewedAt (-Real.log R)).exitTime W
      = e.exitTime (shrink R W) + Real.log R := by
    have hset : {s | (e.viewedAt (-Real.log R)).η s ∉ points W}
        = (OrderIso.addRight (Real.log R)) '' T := by
      ext s
      constructor
      · intro hs
        refine ⟨s - Real.log R, (hmem _).2 ?_, by simp⟩
        change (e.viewedAt (-Real.log R)).η s ∉ points W at hs
        rwa [hη] at hs
      · rintro ⟨t, ht, rfl⟩
        change (e.viewedAt (-Real.log R)).η (t + Real.log R) ∉ points W
        rw [hη, add_sub_cancel_right]
        exact (hmem t).1 ht
    change sInf {s | (e.viewedAt (-Real.log R)).η s ∉ points W} = sInf T + Real.log R
    rw [hset]
    exact ((OrderIso.addRight (Real.log R)).map_csInf' (s := T) hit hbdd).symm
  have hg : Continuous (dilation R) :=
    (Homeomorph.mulLeft₀ (R:ℂ) (by exact_mod_cast hR.ne')).onePointCongr.continuous
  unfold PlaneRay.exitPath
  rw [htime]
  refine Eq.symm ((N5_2.map_ofFun (F := prefixFun e (e.exitTime (shrink R W)))
    (continuous_prefixFun he _).continuousOn hg).trans ?_)
  refine congrArg Curve.ofFun (funext fun t => ?_)
  unfold prefixFun
  simp only [Function.comp_apply]
  split_ifs with ht
  · change pt ((R:ℂ)*0) = pt 0
    rw [mul_zero]
  · change pt ((R:ℂ)*e.η (e.exitTime (shrink R W) + Real.log t)) = _
    rw [hη]
    congr 3
    ring

/-- `branch_graph` together with the plane flow samples: the flow line of angle `π/2` of the field
`h` from `z`, seen from `z` and dilated by `R`, is the same function of the field
`u ↦ (h (z + u/R) + πσ/2)`. -/
theorem branch_scaled {U : Window} {m : ℂ → ℝ} (hU : properData U m) (n : ℕ) :
    ∃ G : ModField (exhauster U (n+1)) (Seed.flow 2 0 0).r → Curve, Measurable G ∧
      (∀ᵐ y ∂maximal (Seed.flow 2 0 0) U m, (y.1 n).exitPath (exhauster U n) =
        G (reduceField (Seed.flow 2 0 0).r (restrictField (exhauster U (n+1)) y.2))) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
        (Y : Ω → Ray),
        RaySample (Background.plane (period 2)) (Seed.flow 2 0 0) P z (π/2) h Y →
        ∀ R : ℝ, 0 < R → ∀ᵐ x ∂P, ∀ g : PlaneField,
          reduceField (Seed.flow 2 0 0).r g = reduceField (Seed.flow 2 0 0).r
            (pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => 0)
              (moveField ⊤ z (π/2 * (Seed.flow 2 0 0).σ) (h x))) →
          ∀ k, points (shrink R (exhauster U n)) ⊆ points (exhauster ⊤ k) →
            ((Y x k).exitPath (shrink R (exhauster U n))).map (dilation R) =
              G (reduceField (Seed.flow 2 0 0).r
                (restrictField (exhauster U (n+1)) g))) := by
  set p := Seed.flow 2 0 0 with hpdef
  obtain ⟨G, hG, hmax, hplane⟩ := branch_graph U m hU n
  refine ⟨G, hG, hmax, ?_⟩
  intro Ω _ P z h Y hY R hR
  have hp : p.good := PlaneTurn.flow_good (by norm_num [flowing])
  have hV : exitWindow (exhauster U n) U := ((exhausts_of hU.2.1 hU.2.2.1).1 n).1
  have hex : Exhausts ⊤ (exhauster ⊤) :=
    exhausts_of (U := ⊤) (show IsConnected (univ : Set ℂ) from isConnected_univ) trivial
  obtain ⟨-, -, hY⟩ := hY
  dsimp only at hY
  rw [ite_eq_left (show (Background.plane (period 2)).U = ⊤ from rfl)] at hY
  obtain ⟨e, hlaw, hal⟩ := hY
  have hQ : ∀ᵐ q ∂entrance p, q.1.generated ∧ q.1 ∈ planeCont ∧
      ∀ (j : ℤ) (g : PlaneField),
        reduceField p.r g = (N24_4.rescale p (-Real.log R) q).2 →
          (liftRay (N24_4.rescale p (-Real.log R) q).1 j).exitPath (exhauster U n) =
            G (reduceField p.r (restrictField (exhauster U (n+1)) g)) := by
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    filter_upwards [hgen, entrance_planeCont p hp,
      (N24_4.stationary hp (-Real.log R)).quasiMeasurePreserving.ae hplane] with q h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [← hlaw.2] at hQ
  filter_upwards [ae_of_ae_map hlaw.1 hQ, hal] with x hx ha g hg k hk
  obtain ⟨hgen, hcont, hrs⟩ := hx
  obtain ⟨i, -, hγ⟩ := ha
  set W := exhauster U n with hW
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

/-- The branch from `w i` of a tree sample and the plane flow samples are one function of the
local field. -/
theorem branch_sample_scaled {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window}
    {m : ℂ → ℝ} {θ : ℝ} {z w : ℕ → ℂ} (T : TreeSample U Ω) (hv : T.valid P m 2 θ z w)
    (i n : ℕ) :
    ∃ G : ModField (exhauster (around U (w i)) (n+1)) (Seed.flow 2 0 0).r → Curve,
      Measurable G ∧
      (∀ᵐ x ∂P, (T.extra x i n).exitPath (exhauster (around U (w i)) n) =
        G (reduceField (Seed.flow 2 0 0).r (restrictField (exhauster (around U (w i)) (n+1))
          (moveField (around U (w i)) (w i) (θ * (Seed.flow 2 0 0).σ) (T.field x))))) ∧
      (∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (z' : ℂ) (h : Ω' → PlaneField)
        (Y : Ω' → Ray),
        RaySample (Background.plane (period 2)) (Seed.flow 2 0 0) P' z' (π/2) h Y →
        ∀ R : ℝ, 0 < R → ∀ᵐ x ∂P', ∀ g : PlaneField,
          reduceField (Seed.flow 2 0 0).r g = reduceField (Seed.flow 2 0 0).r
            (pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => 0)
              (moveField ⊤ z' (π/2 * (Seed.flow 2 0 0).σ) (h x))) →
          ∀ k, points (shrink R (exhauster (around U (w i)) n)) ⊆ points (exhauster ⊤ k) →
            ((Y x k).exitPath (shrink R (exhauster (around U (w i)) n))).map (dilation R) =
              G (reduceField (Seed.flow 2 0 0).r
                (restrictField (exhauster (around U (w i)) (n+1)) g))) := by
  obtain ⟨hmean, -, -, hsame⟩ := hv
  obtain ⟨hGr, htop, hcon, hharm⟩ := hmean
  have hray := hsame.2.2.2.2 i
  have hz : w i ∈ points U := hray.1
  have hb : (Background.proper U m).valid := Or.inl ⟨hGr, htop, hharm, rfl⟩
  have hpd := N25_1.properData_around hb hcon htop hz (θ * (Seed.flow 2 0 0).σ)
  have hlaw := hray.2.2
  dsimp only at hlaw
  rw [ite_eq_right (c := (Background.proper U m).U = ⊤) htop] at hlaw
  obtain ⟨G, hG, hmax, hplane⟩ := branch_scaled hpd n
  refine ⟨G, hG, ?_, hplane⟩
  rw [show maximal (Seed.flow 2 0 0) (around (Background.proper U m).U (w i))
      (fun u => (Background.proper U m).m (u + w i) + θ * (Seed.flow 2 0 0).σ)
    = P.map (fun x => (T.extra x i, moveField (around U (w i)) (w i)
        (θ * (Seed.flow 2 0 0).σ) (T.field x))) from hlaw.2.symm] at hmax
  exact ae_of_ae_map hlaw.1 hmax

end IGBlueprint.Lib.N35_1
