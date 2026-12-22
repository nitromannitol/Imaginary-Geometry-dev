import IGBlueprint.Lib.N43_1FinRcv
import IGBlueprint.Lib.N8_1Fin
import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N26_4Fin

/-!
# Node 43.1: the chord without forces, in one cap

`bare_cap`: almost surely every stretch of the chord without forces which stays in a cap is represented
by the codes of any dense list of seeds and any basis of windows. The proof reads the chord as the tail
of a stopped flow line, uses the short helpers there, and returns to the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N27_1Fin (kcap inest phys)
open IGBlueprint.Lib.N27_3Fin (capT recT own_law)
open IGBlueprint.Lib.N27_5Fin (TipX Matched mid points_mid tmG)
open IGBlueprint.Lib.N24_3Fin (SC flat_flow)

local notation "I" => unitInterval

theorem Hits.mono {R R' : Set Sph → Curve → Curve → Prop} {ι : Type} {p : Seed} {c : ℝ} {q : ℕ → ℂ}
    {w : ι → Window × Window} {U : Window} {h : Fld U} {O O' D D' : Set ℂ} {A : Curve}
    (hR : ∀ e, R (pt '' O) A e → R' (pt '' O') A e) (hD : D ⊆ D') (H : Hits R p c q w h O D A) :
    Hits R' p c q w h O' D' A := by
  obtain ⟨j, l, h1, h2, h3⟩ := H; exact ⟨j, l, h1, h2.trans hD, hR _ h3⟩

/-- A convex window is conformally a disk. -/
theorem sc_convex {W : Window} (hc : Convex ℝ (points W)) (hne : (points W).Nonempty)
    (hW : points W ≠ univ) : SC (points W) := by
  obtain ⟨z, hz⟩ := hne
  have hsc : IsSimplyConnected (points W) := by
    have := hc.contractibleSpace ⟨z, hz⟩
    show SimplyConnectedSpace (points W)
    infer_instance
  obtain ⟨φ, ⟨h1, h2⟩, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto W.isOpen
    ⟨⟨z, hz⟩, hc.isPreconnected⟩ hsc hW hz
  exact ⟨φ, h1, h2⟩

/-- A conformal map of a window onto its image. -/
theorem conf_of {W : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} (hsc : SC (points W))
    (hfd : DifferentiableOn ℂ f (points W)) (hfi : InjOn f (points W)) (ha : ContinuousOn a (points W))
    (harg : ∀ u ∈ points W, ArgOf (a u) (deriv f u)) :
    points (imW f W) = f '' points W ∧ Conf W (imW f W) f (Function.invFunOn f (points W)) a := by
  have ho : IsOpen (f '' points W) := SmallGammaGeodesics.CC.isOpen_image_conf W.isOpen hfd hfi
  have hp : points (imW f W) = f '' points W := ho.interior_eq
  have hb : BijOn f (points W) (points (imW f W)) := by rw [hp]; exact hfi.bijOn_image
  refine ⟨hp, hsc, ?_, hfd, hb, ⟨hfi.leftInvOn_invFunOn, hb.surjOn.rightInvOn_invFunOn⟩, ha, harg⟩
  obtain ⟨φ, h1, h2⟩ := hsc
  exact ⟨f ∘ φ, hfd.comp h1 h2.mapsTo, hb.comp h2⟩

/-- Facts on the chord without forces. -/
theorem bare_facts {k : ℝ} (hk : flowing k) : ∀ᵐ w ∂paired k Word.bare,
    w.1.Simple ∧ w.1.start = pt 0 ∧ w.1.trace ⊆ closure half ∧ w.1.finish = pole := by
  have hr := N27_5Fin.bare_ready
  have hcum : ∀ s r, 0 ≤ r → -2 < Word.bare.cum s r := fun s r _ => by
    have : Word.bare.cum s r = 0 := by cases s <;> exact Finset.sum_eq_zero fun i _ => i.elim0
    rw [this]; norm_num
  have h1 := N8_1Fin.ae_simple (s := .left) ⟨hk.1, hk.2.le⟩ hr fun r hr => hcum _ r hr
  have h2 := N6_3.ae_finish_legal hk.1 (w := Word.bare) ⟨hr.1, hcum⟩
  rw [← N15_6.paired_fst hk.1 hr.1] at h1 h2
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, ae_of_ae_map measurable_fst.aemeasurable h2,
    N4_1.ae_paired_geom hk.1 hr.1] with w w1 w2 w3
  exact ⟨w1, w3.1, w3.2, w2⟩

theorem tmG_flow {k : ℝ} (hk : 0 < k) (K : Set ℂ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (u : ℂ) :
    tmG (.flow k 0 0) K ℓ₁ ℓ₂ ℓ₃ u = -chi k * N27_1Fin.aC K ℓ₁ ℓ₂ ℓ₃ u := by
  have h := flat_flow hk
  have hA : (Seed.flow k 0 0).A = 0 := by
    have h1 : (Seed.flow k 0 0).a = 2 * (Seed.flow k 0 0).σ + (Seed.flow k 0 0).A := rfl
    have := h.a; linarith
  unfold tmG
  rw [hA, h.b]
  show -chi k * _ - 0 * _ - 0 * _ = _
  ring

/-- The field of the chord, read from the physical field. -/
theorem field_chart {k : ℝ} {U : Window} {z : ℂ} {M : Window} {Φ : ℂ → ℂ} {α β : ℂ → ℝ}
    (hd : DifferentiableOn ℂ Φ (points M)) (hi : InjOn Φ (points M))
    (hm : MapsTo Φ (points M) (points (around U z))) (hα : ContinuousOn α (points M))
    (hβ : ∀ u ∈ points M, β u = -chi k * α u) {h : Fld U} {X : Fld (around U z)}
    (hX : X = moveField (around U z) z 0 h) {Y : Window} (hMY : M ≤ Y) {g : Fld Y}
    (hg : restrictField M g = pullAdd M Φ β X) {O : Window} (hO : points O ⊆ points M) :
    restrictField O g = pullAdd O (fun u => Φ u + z) (fun v => -chi k * α v) h := by
  have hβc : ContinuousOn β (points M) := (continuousOn_const.mul hα).congr hβ
  have q1 := N4_6FieldCompose.pullAdd_comp (U := U) (V := around U z) (W := M) (f := fun w => w + z)
    (g := Φ) (a := fun _ => 0) (b := β) (differentiable_id.add_const z).differentiableOn
    (add_left_injective z).injOn (fun w hw => N25_1Fin.mem_around.1 hw) continuousOn_const hd hi hm hβc h
  have q2 := N4_6FieldCompose.pullAdd_comp (U := U) (V := M) (W := O) (f := fun u => Φ u + z)
    (g := fun v => v) (a := fun v => 0 + β v) (b := fun _ => 0) (hd.add_const z)
    (fun u hu v hv h => hi hu hv (add_right_cancel h)) (fun u hu => N25_1Fin.mem_around.1 (hm hu))
    (continuousOn_const.add hβc) differentiableOn_id (injOn_id _) (fun v hv => hO hv) continuousOn_const h
  have q3 : restrictField O g = restrictField O (restrictField M g) := by
    rw [← N27_3Fin.pullAdd_self hO, ← N27_3Fin.pullAdd_self hMY, ← N27_3Fin.pullAdd_self (hO.trans hMY)]
    have q4 := N4_6FieldCompose.pullAdd_comp (U := Y) (V := M) (W := O) (f := fun v => v) (g := fun v => v)
      (a := fun _ => 0) (b := fun _ => 0) differentiableOn_id (injOn_id _) (fun v hv => hMY hv)
      continuousOn_const differentiableOn_id (injOn_id _) (fun v hv => hO hv) continuousOn_const g
    exact (q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero 0) g)).symm
  rw [q3, hg, hX]
  refine (congrArg (restrictField O) q1).trans ?_
  rw [← N27_3Fin.pullAdd_self hO]
  refine q2.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v hv => ?_) h)
  show 0 + β v + 0 = -chi k * α v
  rw [hβ v (hO hv)]; ring

/-- Some fibre of a stopped flow line carries the tests at every scale. -/
theorem exists_fibre {k : ℝ} (hk : flowing k) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) {P : ExitPair U → Prop} (hP : ∀ᵐ x ∂exitJoint (.flow k 0 0) m V U, P x) :
    ∃ (e : PlaneRay) (σ T : ℝ), e.geometricTo T ∧ σ ≤ T ∧ e.X σ ∈ Ioo 0 (2 * π) ∧ e.η σ ∈ points V ∧
      ∃ κ : Measure (ExitPair U), IsProbabilityMeasure κ ∧
        (∀ᵐ x' ∂κ, x'.1.absolute σ = e.absolute σ ∧ Adm (.flow k 0 0) V x'.1) ∧
        (∀ᵐ x' ∂κ, P x' ∧ σ < x'.1.exitTime V) ∧
        ∀ (o : Opening) (N : Nest), o.a = e.lifted (Seed.flow k 0 0).ρ σ → o.usable N → o.unforced →
          MapsTo (phys (e.trace σ) o) (closure (points N.outer.inside)) (points V) →
          o.tested N k (κ.map (o.fromExit N (.flow k 0 0) σ)) := by
  set J := exitJoint (.flow k 0 0) m V U with hJ
  have hall : ∀ n : ℕ, ∀ᵐ x ∂J, -(n : ℝ) < x.1.exitTime V → ∃ (e : PlaneRay) (σ T : ℝ),
      e.geometricTo T ∧ σ ≤ T ∧ e.X σ ∈ Ioo 0 (2 * π) ∧ e.η σ ∈ points V ∧
      ∃ κ : Measure (ExitPair U), IsProbabilityMeasure κ ∧
        (∀ᵐ x' ∂κ, x'.1.absolute σ = e.absolute σ ∧ Adm (.flow k 0 0) V x'.1) ∧
        (∀ᵐ x' ∂κ, P x' ∧ σ < x'.1.exitTime V) ∧
        ∀ (o : Opening) (N : Nest), o.a = e.lifted (Seed.flow k 0 0).ρ σ → o.usable N → o.unforced →
          MapsTo (phys (e.trace σ) o) (closure (points N.outer.inside)) (points V) →
          o.tested N k (κ.map (o.fromExit N (.flow k 0 0) σ)) := by
    intro n
    obtain ⟨h1, h2, h3, h4, h5, K, hK, h6⟩ := own_law hk hU hV (-(n : ℝ))
    have h7 := N27_1Fin.fibre_ae hK hP
    filter_upwards [h4, h6, h7] with x ⟨x1, x2⟩ ⟨x3, x4, x5⟩ x6 hlt
    set σ := -(n : ℝ) with hσ
    have hc : capT V σ x.1 = σ := min_eq_left hlt.le
    have hrec : recT V σ x = (σ, x.1.absolute σ) := by unfold recT; rw [hc]
    have hg : x.1.geometricTo (x.1.exitTime V) := x1.2.1.1
    have hin : x.1.η σ ∈ points V := x1.leaves.2 σ hlt
    refine ⟨x.1, σ, x.1.exitTime V, hg, hlt.le, x2 hlt.le, hin, K (recT V σ x), x3, ?_, ?_, ?_⟩
    · filter_upwards [x4] with x' ⟨y1, y2⟩
      refine ⟨?_, y2⟩
      rw [hrec] at y1
      have y3 : capT V σ x'.1 = σ := congrArg Prod.fst y1
      have y4 : x'.1.absolute (capT V σ x'.1) = x.1.absolute σ := congrArg Prod.snd y1
      rwa [y3] at y4
    · filter_upwards [x4, x6] with x' ⟨y1, y2⟩ y5
      refine ⟨y5, ?_⟩
      rw [hrec] at y1
      have y3 : capT V σ x'.1 = σ := congrArg Prod.fst y1
      have y4 : x'.1.absolute (capT V σ x'.1) = x.1.absolute σ := congrArg Prod.snd y1
      rw [y3] at y4
      refine lt_of_le_of_ne (by rw [← y3]; exact min_le_right _ _) fun h => ?_
      have y6 : x'.1.η σ = x.1.η σ := by
        have := congrArg (fun a : PlaneRay => a.η σ) y4
        simpa [PlaneRay.absolute] using this
      exact y2.1.1 (by rw [← h, y6]; exact hin)
    · intro o N ho hu huf hm
      have e1 : (recT V σ x).1 = σ := by rw [hrec]
      have e2 : (recT V σ x).2 = x.1.absolute σ := by rw [hrec]
      have := x5 o N (by
        rw [e1, e2, ho]
        simp [PlaneRay.lifted, PlaneRay.V, PlaneRay.absolute]) hu huf (by
        rw [e1, e2, N27_3Fin.inv_absolute]
        rw [show localCoord (x.1.inv σ) ∘ o.f = phys (x.1.trace σ) o from
          funext fun z => N27_3Fin.inv_eq hg hlt.le _]
        exact hm)
      rwa [e1] at this
  obtain ⟨h1, -⟩ := own_law hk hU hV 0
  have hne : NeZero J := ⟨h1.ne_zero⟩
  obtain ⟨x, hx⟩ := (ae_all_iff.2 hall).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (-(x.1.exitTime V))
  exact hx n (by linarith)

/-- **The chord without forces in one cap.** -/
theorem bare_cap {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    {a D : ℝ} (ha : 0 < a) (hD : 0 < D) {q₀ : ℕ → ℂ} (hq₀ : denseList hWin q₀) {ι₀ : Type} [Countable ι₀]
    {w₀ : ι₀ → Window × Window} (hw₀ : Basis (points hWin) w₀) :
    ∀ᵐ w ∂paired k Word.bare, ∀ t t', 0 < t → t < t' → t' ≤ 1 →
      (∀ s ∈ Ioc 0 t', w.1.run s ∈ pt '' kcap a (D / 4)) →
      ∀ O D' : Set ℂ, IsOpen O → IsOpen D' → D' ⊆ points (mid a D) → w.1.run t ∈ pt '' O →
        (w.1.part t t').trace ⊆ pt '' D' →
        Hits RepW (.flow k 0 0) 0 q₀ w₀ w.2 O D' (w.1.part t t') := by
  have hbr := N27_5Fin.bare_ready
  -- the physical domain
  obtain ⟨hUG, hUc, hU0, hUt, hUm⟩ := N26_4Fin.disk_data
  have hexd : ∃ d : ℕ → ℂ, denseList dWin d := by
    have hne : Nonempty (points dWin) := ⟨⟨0, hU0⟩⟩
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (points dWin)
    refine ⟨fun n => (u n : ℂ), ?_, fun x hx => ?_⟩
    · rintro _ ⟨n, rfl⟩; exact (u n).2
    · have h1 : (⟨x, hx⟩ : points dWin) ∈ closure (range u) := hu _
      have h2 := image_closure_subset_closure_image (f := ((↑) : points dWin → ℂ)) continuous_subtype_val
        ⟨_, h1, rfl⟩
      rwa [← range_comp] at h2
  obtain ⟨q, hq⟩ := hexd
  have hwd := ratW_basis (points dWin)
  set V := around halfWin 0 with hVd
  have hVe : exitWindow V (around dWin 0) := exit_around N26_4Fin.half_exit.1 N26_4Fin.half_exit.2.1
    N26_4Fin.half_exit.2.2
  have hVU : V ≤ around dWin 0 := subset_closure.trans hVe.2.2.2
  have hdat := N30_2Around.properData_around (0 : ℝ) hUG hUt hUc hUm hU0
  have hrec := ae_exit hk hS hF hUG hUt hUc hUm hU0 hq hwd hVe
  obtain ⟨e, σ, T, hg, hσT, hX, hin, κ, hκ, hκ1, hκ2, hκ3⟩ := exists_fibre hk hdat hVe hrec
  have hgood := N26_1Fin.flow_good k hk
  obtain ⟨o, G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, X⟩ := exists_tip hg hσT (p := .flow k 0 0) hgood.2 hX hin ha hD
  have ht := hκ3 o (inest G k₀ a D) X.w X.usable X.unf X.maps
  have hback := X.to_chord hVU hgood hg hσT hκ1 ht hκ2
  -- the chart
  have hmidH : ∀ u ∈ points (mid a D), u ∈ H := fun u hu => N27_5Fin.mid_up hu
  have hmidle : mid a D ≤ hWin := fun u hu => hmidH u hu
  set Φ : ℂ → ℂ := fun u => phys (e.trace σ) o (G u) with hΦ
  have hLift := X.C.aC_lift X.L
  have hΦd : DifferentiableOn ℂ Φ (points (mid a D)) := X.C.phys_diff.mono hmidH
  have hΦi : InjOn Φ (points (mid a D)) := X.C.phys_inj.mono hmidH
  have hmidc : Convex ℝ (points (mid a D)) := by rw [points_mid]; exact N27_1Fin.convex_kcap _ _
  have hmidn : (points (mid a D)).Nonempty := by
    have h1 := N27_1Fin.kcap_region (h := a) (d := D / 4) ha (by linarith)
    obtain ⟨y, hy⟩ := h1.conn.nonempty
    exact ⟨y, kcap_mid hD hy⟩
  have hmidu : points (mid a D) ≠ univ := fun h => by
    have : (0 : ℂ) ∈ H := hmidH 0 (by rw [h]; exact mem_univ _)
    exact lt_irrefl (0 : ℝ) this
  obtain ⟨hVp, hC⟩ := conf_of (W := mid a D) (f := fun u => Φ u + 0)
    (a := N27_1Fin.aC (e.trace σ) ℓ₁ ℓ₂ ℓ₃) (sc_convex hmidc hmidn hmidu) (hΦd.add_const 0)
    (fun u hu v hv h => hΦi hu hv (add_right_cancel h)) (hLift.1.mono hmidH)
    (fun u hu => by rw [deriv_add_const]; exact hLift.2 u (hmidH u hu))
  set F' : ℂ → ℂ := fun u => Φ u + 0 with hF'
  set V' := imW F' (mid a D) with hV'
  set G' := Function.invFunOn F' (points (mid a D)) with hG'
  have hV'U : V' ≤ dWin := by
    show points V' ⊆ points dWin
    rw [hVp]
    rintro _ ⟨u, hu, rfl⟩
    exact N25_1Fin.mem_around.1 (X.mapsV hVU hu)
  obtain ⟨en, hen⟩ := exists_enum_dense hq hV'U (by rw [hVp]; exact hmidn.image _)
  -- the laws in the half-plane
  have hHG : Greenian hWin := ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩, N4_1.hWin_adm'⟩
  have hHt : hWin ≠ ⊤ := fun h => by
    have h1 : (0 : ℂ) ∈ points hWin := by rw [h]; exact mem_univ _
    exact lt_irrefl (0 : ℝ) h1
  have hHc : IsConnected (points hWin) := ⟨hHG.1, (convex_halfSpace_im_gt 0).isPreconnected⟩
  have hHm : Harmonic (points hWin) (Word.bare.mean k) := (N4_1.mean_spec' k Word.bare).1
  have hlaw : (paired k Word.bare).map Prod.snd = gffLaw hWin (Word.bare.mean k) := N4_1.paired_snd' hk.1 hbr.1
  have f1 := ae_chart hk hF hC hHG hHt hHc hmidle hHm 0 hwd hV'U (q := q) (e := en)
  have f2 : ∀ᵐ g ∂gffLaw hWin (Word.bare.mean k), ∀ n (i : {l // closure (points (ratW (points dWin) l).2) ⊆ points V'}),
      G' (q (en n)) ∈ points (pullW G' (ratW (points dWin)) (points V') i).1 → ∀ e', e' = codeO (.flow k 0 0)
        (G' (q (en n))) (0 * (Seed.flow k 0 0).σ) (pullW G' (ratW (points dWin)) (points V') i).1
          (pullW G' (ratW (points dWin)) (points V') i).2
          (restrictField (pullW G' (ratW (points dWin)) (points V') i).2 g) →
        ∀ t t', 0 < t → t < t' → t' ≤ 1 → New e'.rep t t' → ∀ O D : Set ℂ, IsOpen O → IsOpen D →
          e'.run t ∈ pt '' O → (e'.part t t').trace ⊆ pt '' D → D ⊆ points hWin →
          Hits RepF (.flow k 0 0) (0 * (Seed.flow k 0 0).σ) q₀ w₀ g O D (e'.part t t') := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    by_cases hz : G' (q (en n)) ∈ points (pullW G' (ratW (points dWin)) (points V') i).1
    · filter_upwards [ae_codes hk hS hF hHG hHt hHc hHm 0
        (((hC.pull_basis hwd hV'U).pair i).mono (((hC.pull_basis hwd hV'U).pair i).sub.trans hmidle)) hz hq₀ hw₀]
        with g hg _ using hg
    · exact ae_of_all _ fun g hg => absurd hg hz
  rw [← hlaw] at f1 f2
  filter_upwards [hback, bare_facts hk, ae_of_ae_map measurable_snd.aemeasurable f1,
    ae_of_ae_map measurable_snd.aemeasurable f2] with w ⟨x', ⟨x1, x2⟩, ⟨x3, x4⟩, x5⟩ ⟨w1, w2, w3, w4⟩ g1 g2
  intro t t' ht htt ht1 hcap O D' hO hD' hDm hrO htr
  obtain ⟨h, hh, hphys⟩ := receive X hVU x3 x4 x2 x5 w1 w2 w3 w4 x1
  have hch : ChartOk k (0 * (Seed.flow k 0 0).σ) (mid a D) V' F' G' q en (ratW (points dWin)) w.2 h :=
    g1 dWin h hV'U fun O' _ hO' => field_chart hΦd hΦi (X.mapsV hVU) (hLift.1.mono hmidH)
      (fun u _ => tmG_flow hk.1 _ _ _ _ u) hh hmidle x5.2 (subset_closure.trans hO')
  have h1 := hphys t t' ht htt ht1 hcap O D' hO hD' hDm hrO htr
  replace h1 : Hits RepF (.flow k 0 0) (0 * (Seed.flow k 0 0).σ) q (ratW (points dWin)) h
      (F' '' (O ∩ points (mid a D))) (F' '' D') ((w.1.part t t').map (atInfinity F')) := by
    rw [zero_mul]; exact h1
  suffices hs : Hits RepW (.flow k 0 0) (0 * (Seed.flow k 0 0).σ) q₀ w₀ w.2 O D' (w.1.part t t') by
    rwa [zero_mul] at hs
  -- the stretch is compact in the cap
  set K := (fun s => value (w.1.run s)) '' Icc t t' with hK
  have hcv : ∀ s ∈ Icc t t', value (w.1.run s) ∈ kcap a (D / 4) ∧ w.1.run s = pt (value (w.1.run s)) :=
    fun s hs => by
      obtain ⟨y, hy, h2⟩ := hcap s ⟨ht.trans_le hs.1, hs.2⟩
      rw [← h2]; exact ⟨hy, rfl⟩
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run w.1).continuousOn (s := Icc t t')).congr
      fun y hy => (hcv y hy).2.symm)
  have hKm : K ⊆ points (mid a D) := by
    rintro _ ⟨y, hy, rfl⟩; exact kcap_mid hD (hcv y hy).1
  have hKT : (w.1.part t t').trace ⊆ pt '' K := by
    rw [part_eq_partOf, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    have hu : t + (t' - t) * (u : ℝ) ∈ Icc t t' := ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    rw [← ex_coe, ex_partOf _ u.2, ← run_ex]
    exact ⟨_, ⟨_, hu, rfl⟩, (hcv _ hu).2.symm⟩
  obtain ⟨n, i, a1, a2, a3⟩ := hch.pull hC hwd hV'U hen hKc hKm hKT hDm h1
  obtain ⟨r, r', b1, b2, b3, b4, b5, b6, b7⟩ := a3.trans
  obtain ⟨j, l, c1, c2, c3⟩ := g2 n i a1 _ rfl r r' b1 b2 b3 b5 O D' hO hD' b4 (b6.trans htr) (hDm.trans hmidle)
  exact ⟨j, l, c1, c2, b7 _ c3.toW⟩

end IGBlueprint.Lib.N43_1Fin
