import IGBlueprint.Lib.N35_1Boundary
import IGBlueprint.Lib.N35_1PlaneOrder
import IGBlueprint.Lib.N35_1PortRead
import IGBlueprint.Lib.N35_1Stay
import IGBlueprint.Lib.N35_1BranchWindow
import IGBlueprint.Lib.N35_1ReadTools
import IGBlueprint.Lib.N22_1FiberUniqueRead
import IGBlueprint.Lib.N61_1F

/-! Node 35.1, piece 4: which of two escaping labels is visited first is read from their branches.

The branches are stopped on windows at a positive distance from the disk. There they are one
measurable function of the local field, on the disk and on the plane. On the plane their exit
paths fix the two rays up to a turn, hence the port of the two, hence the order of the two seeds
on the inversion ray. The disk window of a late level carries the statement to the growth. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

/-- Label `i` is visited and label `j` has not been visited by then. -/
def first351 (a : ℂ) (R : ℝ) (w : ℕ → ℂ) (X : Ray) (i j : ℕ) :=
  ∃ s, At351 a R w X i s ∧ ∀ t ≤ s, ¬At351 a R w X j t

/-! ### Stopped rays -/

/-- The levels of a maximal ray are stopped at their windows and admissible up to the exit. -/
theorem stop_regular {p : Seed} (hp : p.good) {U : Window} {m : ℂ → ℝ} (hpd : properData U m)
    (hex : Exhausts U (exhauster U)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Ray} {H : Ω → Fld U}
    (hlaw : HasLawOn P (fun x => (X x, H x)) (maximal p U m)) :
    ∀ᵐ x ∂P, ∀ n, (X x n).stoppedAt (exhauster U n) ∧
      (X x n).admissibleTo ((X x n).exitTime (exhauster U n)) := by
  have hn := n22_1 p U m hp hpd
  have hmax : Maximal p U m (exhauster U) (maximal p U m) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have hstop : ∀ n, ∀ᵐ y ∂maximal p U m, (y.1 n).stoppedAt (exhauster U n) ∧
      (y.1 n).admissibleTo ((y.1 n).exitTime (exhauster U n)) := by
    intro n
    have hpres : ExitPrescription p m (exhauster U n) (exitJoint p m (exhauster U n) U) :=
      Classical.epsilon_spec (hn.1 _ (hex.1 n).1).1.exists
    have h := hpres.2.1
    rw [← (hlevel n).2] at h
    exact (ae_of_ae_map (hlevel n).1 h).mono fun y hy => ⟨hy.1, hy.2.1⟩
  have hall := ae_all_iff.2 hstop
  rw [← hlaw.2] at hall
  exact ae_of_ae_map hlaw.1 hall

theorem stopped_facts {e : PlaneRay} {W : Window} (hs : e.stoppedAt W)
    (ha : e.admissibleTo (e.exitTime W)) :
    Continuous e.η ∧ Tendsto e.η atBot (𝓝 0) ∧ (∃ t, e.η t ∉ points W) ∧
      ∀ t, e.η t = e.η (min (e.exitTime W) t) := by
  set τ := e.exitTime W with hτ
  have hmin : ∀ t, e.η t = e.η (min τ t) := by
    have h : (e.exitRay W).η = fun t => e.η (min τ t) := rfl
    rw [hs.2.2] at h
    exact fun t => congrFun h t
  refine ⟨?_, ha.1.1, ⟨τ, hs.1⟩, hmin⟩
  have h : Continuous fun t => e.η (min τ t) :=
    ha.1.2.2.1.comp_continuous (continuous_const.min continuous_id) fun t => mem_Iic.2 (min_le_left _ _)
  exact h.congr fun t => (hmin t).symm

/-- The law of the ray from the label `l` of a valid tree sample. -/
theorem extra_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ}
    {θ : ℝ} {z w : ℕ → ℂ} (T : TreeSample U Ω) (hv : T.valid P m 2 θ z w) (l : ℕ) :
    properData (around U (w l)) (fun u => m (u + w l) + θ * (Seed.flow 2 0 0).σ) ∧
    HasLawOn P (fun x => (T.extra x l, moveField (around U (w l)) (w l)
        (θ * (Seed.flow 2 0 0).σ) (T.field x)))
      (maximal (Seed.flow 2 0 0) (around U (w l))
        (fun u => m (u + w l) + θ * (Seed.flow 2 0 0).σ)) := by
  obtain ⟨hmean, -, -, hsame⟩ := hv
  obtain ⟨hGr, htop, hcon, hharm⟩ := hmean
  have hray := hsame.2.2.2.2 l
  have hz : w l ∈ points U := hray.1
  have hb : (Background.proper U m).valid := Or.inl ⟨hGr, htop, hharm, rfl⟩
  have hpd := N25_1.properData_around hb hcon htop hz (θ * (Seed.flow 2 0 0).σ)
  have hlaw := hray.2.2
  dsimp only at hlaw
  rw [ite_eq_right (show (Background.proper U m).U ≠ ⊤ from htop)] at hlaw
  exact ⟨hpd, hlaw⟩

/-! ### The branch as it is observed -/

/-- The branch from `w` in the family `Y`, stopped on the window `W` around `w` and divided
by `R`. -/
def readB (R : ℝ) (w : ℂ) (N : ℕ) (W : Window) (Y : OpenPath) : Curve :=
  (((Y N).map (translate (-w))).through (pt '' points W)ᶜ).map (dilation R⁻¹)

theorem map_translate_cancel (z : ℂ) (c : Curve) :
    (c.map (translate z)).map (translate (-z)) = c := by
  rw [N61_1.map_comp_curve (N30_2Trace.continuous_translate z)
    (N30_2Trace.continuous_translate (-z))]
  have h : (translate (-z) : Sph → Sph) ∘ translate z = id :=
    funext fun q => N27_4.translate_cancel z q
  rw [h]
  exact N61_1.map_id_curve c

theorem readB_eq {R : ℝ} {w : ℂ} {N : ℕ} {V W : Window} {Y : OpenPath} {e : PlaneRay}
    (hY : Y N = (e.exitPath W).map (translate w))
    (hV : 0 ∈ points V) (hW : 0 ∈ points W) (hVW : points V ⊆ points W) (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (hHit : ∃ t, e.η t ∉ points W) :
    readB R w N V Y = (e.exitPath V).map (dilation R⁻¹) ∧
      e.exitTime V ≤ e.exitTime W := by
  have hHitV : ∃ t, e.η t ∉ points V := hHit.imp fun t ht h => ht (hVW h)
  have hle : e.exitTime V ≤ e.exitTime W := by
    obtain ⟨-, h2⟩ := first_hit hV hc h0 hHitV
    obtain ⟨h3, -⟩ := first_hit hW hc h0 hHit
    exact le_of_not_gt fun h => h3 (hVW (h2 _ h))
  refine ⟨?_, hle⟩
  unfold readB
  rw [hY, map_translate_cancel]
  change (((e.prefixTo (e.exitTime W)).through (pt '' points V)ᶜ).map (dilation R⁻¹)) = _
  rw [prefix_through hV hc h0 hHitV hle]

/-! ### The branch on the plane -/

/-- The plane field seen from `zz` and dilated by `1/R`. -/
def blow (R : ℝ) (zz : ℂ) (x : PlaneField) : PlaneField :=
  pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => 0) (moveField ⊤ zz (π/2 * (Seed.flow 2 0 0).σ) x)

theorem measurable_blow {R : ℝ} (hR : R ≠ 0) (zz : ℂ) : Measurable (blow R zz) := by
  have hR' : (R:ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hR)
  have h1 : Measurable (pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => (0:ℝ)) : PlaneField → PlaneField) :=
    N25_6.measurable_pullAdd_window (b := fun _ => (0:ℝ)) (differentiableOn_id.const_mul _)
      (fun u _ v _ huv => mul_left_cancel₀ hR' huv) (fun _ _ => trivial) continuousOn_const
  exact h1.comp (N25_1.measurable_moveField zz _ fun _ _ => trivial)

/-- The function `G` of the local field at `zz`, in the scale of the plane. -/
def planeB (R : ℝ) (zz : ℂ) {O : Window} (G : ModField O (Seed.flow 2 0 0).r → Curve)
    (x : PlaneField) : Curve :=
  (G (reduceField (Seed.flow 2 0 0).r (restrictField O (blow R zz x)))).map (dilation R⁻¹)

theorem measurable_planeB {R : ℝ} (hR : R ≠ 0) (zz : ℂ) {O : Window}
    {G : ModField O (Seed.flow 2 0 0).r → Curve} (hG : Measurable G) :
    Measurable (planeB R zz G) := by
  have hred : Measurable (reduceField (U := O) (Seed.flow 2 0 0).r) := fun _ h => h
  exact (N61_1.measurable_cmap (N61_1.continuous_dilation (inv_ne_zero hR))).comp
    (hG.comp (hred.comp ((N2_3R.measurable_restrictField (show O ≤ ⊤ from le_top)).comp
      (measurable_blow hR zz))))

/-- **The branch on the plane is a measurable function of the field.** -/
theorem plane_branch {R : ℝ} (hR : 0 < R) {Pl : Measure PlaneField} {zz : ℂ}
    {Y : PlaneField → Ray}
    (hY : RaySample (.plane (period 2)) (Seed.flow 2 0 0) Pl zz (π/2) id Y)
    (V O : ℕ → Window) (h0V : ∀ k, 0 ∈ points (V k))
    (hcV : ∀ k, IsCompact (closure (points (V k))))
    (G : ∀ k, ModField (O k) (Seed.flow 2 0 0).r → Curve)
    (hG : ∀ k, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
      (Y : Ω → Ray), RaySample (Background.plane (period 2)) (Seed.flow 2 0 0) P z (π/2) h Y →
      ∀ R : ℝ, 0 < R → ∀ᵐ x ∂P, ∀ g : PlaneField,
        reduceField (Seed.flow 2 0 0).r g = reduceField (Seed.flow 2 0 0).r
          (pullAdd ⊤ (fun u => (R:ℂ)⁻¹*u) (fun _ => 0)
            (moveField ⊤ z (π/2 * (Seed.flow 2 0 0).σ) (h x))) →
        ∀ k', points (shrink R (V k)) ⊆ points (exhauster ⊤ k') →
          ((Y x k').exitPath (shrink R (V k))).map (dilation R) =
            G k (reduceField (Seed.flow 2 0 0).r (restrictField (O k) g))) :
    ∀ᵐ x ∂Pl, ∃ e : PlaneRay, e ∈ planeCont ∧ (∀ T, e.canonicalTo T) ∧ e.generated ∧
      (∀ n, Y x n = e.exitRay (exhauster ⊤ n)) ∧
      ∀ k, planeB R zz (G k) x = e.exitPath (shrink R (V k)) := by
  have hk2 : flowing 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).1
  have hgood : (Seed.flow 2 0 0).good := PlaneTurn.flow_good hk2
  have h := hY.2.2
  dsimp only at h
  rw [ite_eq_left (c := (Background.plane (period 2)).U = ⊤) rfl] at h
  obtain ⟨E, hE, hseq⟩ := h
  have hq : ∀ᵐ q ∂entrance (Seed.flow 2 0 0), q.1 ∈ planeCont ∧ q.1.canonical := by
    filter_upwards [entrance_planeCont _ hgood, (N24_5.isEntrance hgood).2.2.1] with q h1 h2
    exact ⟨h1, h2⟩
  rw [← hE.2] at hq
  filter_upwards [ae_of_ae_map hE.1 hq, hseq,
    ae_all_iff.2 fun k => hG k Pl zz id Y hY R hR] with x hx hs hp
  obtain ⟨j, -, hj⟩ := hs
  obtain ⟨hpc, hcan⟩ := hx
  set e : PlaneRay := (E x).addIndex j with he
  have hec : e ∈ planeCont := ⟨⟨hpc.1.1.add continuous_const, hpc.1.2⟩, hpc.2⟩
  have hecan : ∀ T, e.canonicalTo T := fun T =>
    ⟨N26_1.geometricTo_addIndex (hcan.2 T).1 j, N26_1.passiveTo_addIndex (hcan.2 T).2 j⟩
  have heg : e.generated := fun T => (hecan T).1
  have hcont : Continuous e.η := hec.1.2
  have h0 : Tendsto e.η atBot (𝓝 0) := (heg 0).1
  have hseqn : ∀ n, Y x n = e.exitRay (exhauster ⊤ n) := fun n => by
    rw [hj]
    rfl
  refine ⟨e, hec, hecan, heg, hseqn, fun k => ?_⟩
  obtain ⟨k', hk'⟩ := (shrink_subset_exhauster hR (W := V k) (hcV k)).exists
  have h0s : 0 ∈ points (shrink R (V k)) := by
    rw [points_shrink]
    change (R:ℂ)*0 ∈ points (V k)
    rw [mul_zero]
    exact h0V k
  have hex : Exhausts ⊤ (exhauster ⊤) :=
    exhausts_of (show IsConnected (points (⊤ : IGBlueprint.Window)) from isConnected_univ) trivial
  have hbm : Bornology.IsBounded (points (exhauster (⊤ : IGBlueprint.Window) k')) :=
    (hex.1 k').1.2.2.1.isBounded.subset subset_closure
  have hHit : ∃ t, e.η t ∉ points (exhauster ⊤ k') :=
    generated_has_exit heg (hex.1 k').1.1 hbm
  have h1 := hp k (blow R zz x) rfl k' hk'
  have h2 : (Y x k').exitPath (shrink R (V k)) = e.exitPath (shrink R (V k)) := by
    rw [hseqn]
    exact exitPath_exitRay h0s hk' hcont h0 hHit
  unfold planeB
  rw [← h1, h2]
  exact N61_1.map_map_dil hR _

/-! ### A branch that stays away from the disk -/

/-- **A branch whose stops stay away is fixed by them.** -/
theorem branch_stays {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {a w zz : ℂ} (hzz : zz = (w-a)/R)
    (hgap : R + 2*δ < ‖w-a‖) {V : ℕ → Window} (hV : Exhausts (far351 a (R+δ) w) V)
    {e : PlaneRay} (hg : e.generated)
    (haway : Away (fun k => e.exitPath (shrink R (V k))) zz (1+2*δ/R)) :
    ∀ t, ∃ k, t ≤ e.exitTime (shrink R (V k)) := by
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hcont : Continuous e.η := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h := (hg (t+1)).2.2.1
    exact h.continuousAt (Iic_mem_nhds (by linarith))
  have h0 : Tendsto e.η atBot (𝓝 0) := (hg 0).1
  have hnorm : ∀ u : ℂ, ‖(R:ℂ)*u + w - a‖ = R * ‖u+zz‖ := by
    intro u
    have h : (R:ℂ)*u + w - a = (R:ℂ) * (u+zz) := by
      rw [hzz]
      field_simp
      ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hpts : ∀ k u, u ∈ points (shrink R (V k)) ↔ (R:ℂ)*u ∈ points (V k) := fun k u => by
    rw [points_shrink]
    rfl
  have hmono : Monotone fun k => points (V k) :=
    monotone_nat_of_le_succ fun k => subset_closure.trans (hV.1 k).2.2
  have h0V : ∀ k, 0 ∈ points (shrink R (V k)) := fun k => by
    rw [hpts, mul_zero]
    exact (hV.1 k).1.1
  have hbdd : ∀ k, Bornology.IsBounded (points (shrink R (V k))) := by
    intro k
    obtain ⟨C0, hC0⟩ := (hV.1 k).1.2.2.1.isBounded.exists_norm_le
    refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := C0/R)).subset fun u hu => ?_
    rw [hpts] at hu
    rw [mem_closedBall_zero_iff, le_div_iff₀ hR]
    have h := hC0 _ (subset_closure hu)
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_comm] at h
  have hexit : ∀ k, ∃ t, e.η t ∉ points (shrink R (V k)) := fun k =>
    generated_has_exit hg (h0V k) (hbdd k)
  set Ω : Set ℂ := {u | 1+δ/R < ‖u+zz‖} with hΩd
  set K : Set ℂ := {u | 1+2*δ/R ≤ ‖u+zz‖} with hKd
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (continuous_id.add continuous_const).norm
  have hK : IsClosed K := isClosed_le continuous_const (continuous_id.add continuous_const).norm
  have hKΩ : K ⊆ Ω := by
    intro u hu
    have h : δ/R < 2*δ/R := div_lt_div_of_pos_right (by linarith) hR
    exact lt_of_lt_of_le (by linarith) (show 1+2*δ/R ≤ ‖u+zz‖ from hu)
  have h0K : (0:ℂ) ∈ K := by
    change 1+2*δ/R ≤ ‖0+zz‖
    have h := hnorm 0
    rw [mul_zero, zero_add] at h
    have e1 : 1+2*δ/R = (R+2*δ)/R := by field_simp
    rw [e1, div_le_iff₀ hR, mul_comm ‖(0:ℂ)+zz‖, ← h]
    exact hgap.le
  have hU : ⋃ k, points (shrink R (V k)) = Ω := by
    ext u
    simp only [mem_iUnion, hpts]
    have h1 : (∃ k, (R:ℂ)*u ∈ points (V k)) ↔ (R:ℂ)*u ∈ points (far351 a (R+δ) w) := by
      rw [← hV.2, mem_iUnion]
    rw [h1, points_far]
    change R+δ < ‖(R:ℂ)*u + w - a‖ ↔ 1+δ/R < ‖u+zz‖
    have e1 : 1+δ/R = (R+δ)/R := by field_simp
    rw [hnorm, e1, div_lt_iff₀ hR, mul_comm]
  have htr : ∀ k t, t ≤ e.exitTime (shrink R (V k)) → e.η t ∈ K := by
    intro k t ht
    refine haway k (e.η t) ?_
    change e.η t ∈ (e.prefixTo (e.exitTime (shrink R (V k)))).finiteTrace
    rw [finiteTrace_prefix hcont h0]
    exact Or.inr ⟨t, ht, rfl⟩
  exact (stays_of_traces hcont h0 hΩ hK hKΩ h0K (fun k => shrink R (V k))
    (fun i j h u hu => (hpts j u).2 (hmono h ((hpts i u).1 hu))) hU (h0V 0) hexit htr).2

/-! ### Which point of the inversion ray is met first -/

/-- **The order of the two seeds on the inversion ray is read from the two stopped branches.** -/
theorem recover_bef {Pl : Measure PlaneField} [IsFiniteMeasure Pl]
    {X : PlaneField → PlaneRay} (hX : AEMeasurable X Pl)
    {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    {Obs : PlaneField → (ℕ → Curve) × (ℕ → Curve)} (hObs : Measurable Obs)
    {S : Set ((ℕ → Curve) × (ℕ → Curve))} (hS : MeasurableSet S)
    (huniq : ∃ E : PlaneField → Prop, (∀ᵐ x ∂Pl, E x) ∧
      ∀ x y, E x → E y → Obs x ∈ S → Obs x = Obs y →
        ((∃ s, (X x).η s = p) ∨ ∃ s, (X x).η s = q) →
        ((∃ s, (X y).η s = p) ∨ ∃ s, (X y).η s = q) →
        ((∃ s, (X x).η s = p ∧ ∀ t ≤ s, (X x).η t ≠ q) ↔
          ∃ s, (X y).η s = p ∧ ∀ t ≤ s, (X y).η t ≠ q))
    (hXr : ∀ᵐ x ∂Pl, Continuous (X x).η ∧ Tendsto (X x).η atBot (𝓝 0)) :
    ∃ H : (ℕ → Curve) × (ℕ → Curve) → Bool, Measurable H ∧
      ∀ᵐ x ∂Pl, ((∃ s, (X x).η s = p) ∨ ∃ s, (X x).η s = q) → Obs x ∈ S →
        (H (Obs x) = true ↔ Bef (X x).η p q) := by
  haveI : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  haveI : Nonempty PlaneField := ⟨0⟩
  set X0 := hX.mk X with hX0
  have hX0m : Measurable X0 := hX.measurable_mk
  have hXX : ∀ᵐ x ∂Pl, X x = X0 x := hX.ae_eq_mk
  have hηm : ∀ t : ℝ, Measurable fun x => (X0 x).η t := fun t =>
    (measurable_pi_apply t).comp (N20_0.measurable_planeη.comp hX0m)
  set f : PlaneField → Bool := fun x => if Bef (X0 x).η p q then true else false with hf
  have hfm : Measurable f :=
    Measurable.ite (measurableSet_bef hηm p q) measurable_const measurable_const
  set Sv : Set PlaneField :=
    ({x | ∃ r : ℚ, Passed (X0 x).η p r} ∪ {x | ∃ r : ℚ, Passed (X0 x).η q r}) ∩ Obs ⁻¹' S
    with hSv
  have hSvm : MeasurableSet Sv :=
    ((measurableSet_visits hηm p).union (measurableSet_visits hηm q)).inter (hS.preimage hObs)
  obtain ⟨E, hE, hU⟩ := huniq
  set Good : Set PlaneField := {x | E x ∧ X x = X0 x ∧ Continuous (X x).η ∧
    Tendsto (X x).η atBot (𝓝 0) ∧ x ∈ Sv} with hGood
  have hGae : ∀ᵐ x ∂Pl.restrict Sv, x ∈ Good := by
    filter_upwards [ae_restrict_of_ae hE, ae_restrict_of_ae hXX, ae_restrict_of_ae hXr,
      ae_restrict_mem hSvm] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3.1, h3.2, h4⟩
  have hvis : ∀ x, X x = X0 x → Continuous (X x).η → Tendsto (X x).η atBot (𝓝 0) → x ∈ Sv →
      (∃ s, (X x).η s = p) ∨ ∃ s, (X x).η s = q := by
    intro x h1 h2 h3 h4
    have h := h4.1
    rw [mem_union, mem_setOf_eq, mem_setOf_eq, ← h1] at h
    rwa [passed_exists h2 h3 hp, passed_exists h2 h3 hq] at h
  have hrec := recovers_of_conull_fiber_unique (P := Pl.restrict Sv) (A := Obs) (X := f)
    hObs hfm hGae (by
      rintro x ⟨hx1, hx2, hx3, hx4, hx5⟩ y ⟨hy1, hy2, hy3, hy4, hy5⟩ hxy
      have h := hU x y hx1 hy1 hx5.2 hxy (hvis x hx2 hx3 hx4 hx5) (hvis y hy2 hy3 hy4 hy5)
      rw [← bef_iff hx3 hx4 hp hq, ← bef_iff hy3 hy4 hp hq, hx2, hy2] at h
      simp only [hf]
      exact if_congr h rfl rfl)
  obtain ⟨-, H, hHm, hH⟩ := hrec
  refine ⟨H, hHm, ?_⟩
  rw [ae_restrict_iff' hSvm] at hH
  filter_upwards [hH, hXX, hXr] with x h1 h2 h3 hv hS'
  have hxSv : x ∈ Sv := by
    refine ⟨?_, hS'⟩
    rw [mem_union, mem_setOf_eq, mem_setOf_eq, ← h2, passed_exists h3.1 h3.2 hp,
      passed_exists h3.1 h3.2 hq]
    exact hv
  rw [h1 hxSv]
  simp only [hf, ← h2]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h

/-! ### The growth -/

/-- The order of the two points on a stopped growth ray is the order of the two labels. -/
theorem first_iff {a : ℂ} {R : ℝ} {w : ℕ → ℂ} {X : Ray}
    (hc : Ray.consistent (exhauster dWin) X)
    (ha : ∀ n, (X n).admissibleTo ((X n).exitTime (exhauster dWin n)))
    (hs : ∀ n, (X n).stoppedAt (exhauster dWin n)) {i j : ℕ}
    (hp : push351 a R (w i) ≠ 0) (hq : push351 a R (w j) ≠ 0)
    {φ : Prop} (hvis : (∃ t, At351 a R w X i t) ∨ ∃ t, At351 a R w X j t)
    (h1 : φ → ∀ M1 : ℕ, ∃ M, M1 ≤ M ∧ (((∃ s, (X M).η s = push351 a R (w i)) ∨
        ∃ s, (X M).η s = push351 a R (w j)) →
      Bef (X M).η (push351 a R (w i)) (push351 a R (w j))))
    (h2 : ∀ M1 : ℕ, (∀ M, M1 ≤ M → ((∃ s, (X M).η s = push351 a R (w i)) ∨
        ∃ s, (X M).η s = push351 a R (w j)) ∧
      Bef (X M).η (push351 a R (w i)) (push351 a R (w j))) → φ) :
    φ ↔ first351 a R w X i j := by
  have hlate : ∀ (l : ℕ) (t : ℝ), At351 a R w X l t → ∀ M0' : ℕ, ∃ M1, M0' ≤ M1 ∧
      ∀ M, M1 ≤ M → t ≤ Ray.endTime dWin X M ∧ (X M).η t = push351 a R (w l) := by
    intro l t ht M0'
    obtain ⟨⟨m1, hm1⟩, hpt⟩ := ht
    refine ⟨max M0' m1, le_max_left _ _, fun M hM => ?_⟩
    have htM : t ≤ Ray.endTime dWin X M :=
      hm1.trans (endTime_mono hc ha ((le_max_right _ _).trans hM)).1
    exact ⟨htM, by rw [← atPoint_disk hc ha htM]; exact hpt⟩
  have hreg : ∀ M, Continuous (X M).η ∧ Tendsto (X M).η atBot (𝓝 0) ∧
      (∀ t, (X M).η t = (X M).η (min (Ray.endTime dWin X M) t)) := fun M => by
    have h := stopped_facts (hs M) (ha M)
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  have hv : ∃ M1 : ℕ, ∀ M, M1 ≤ M → (∃ s, (X M).η s = push351 a R (w i)) ∨
      ∃ s, (X M).η s = push351 a R (w j) := by
    rcases hvis with ⟨t, ht⟩ | ⟨t, ht⟩
    · obtain ⟨M1, -, h⟩ := hlate i t ht 0
      exact ⟨M1, fun M hM => Or.inl ⟨t, (h M hM).2⟩⟩
    · obtain ⟨M1, -, h⟩ := hlate j t ht 0
      exact ⟨M1, fun M hM => Or.inr ⟨t, (h M hM).2⟩⟩
  obtain ⟨M1, hM1⟩ := hv
  constructor
  · intro h
    obtain ⟨M, hM, hbM⟩ := h1 h M1
    have hb := hbM (hM1 M hM)
    obtain ⟨s, hsi, hno⟩ := (bef_iff (hreg M).1 (hreg M).2.1 hp hq).1 hb
    set s' := min (Ray.endTime dWin X M) s with hs'
    have hs'M : s' ≤ Ray.endTime dWin X M := min_le_left _ _
    refine ⟨s', ⟨⟨M, hs'M⟩, ?_⟩, fun t ht hAt => ?_⟩
    · rw [atPoint_disk hc ha hs'M, hs', ← (hreg M).2.2]
      exact hsi
    · have htM : t ≤ Ray.endTime dWin X M := ht.trans hs'M
      refine hno t (ht.trans (min_le_right _ _)) ?_
      rw [← atPoint_disk hc ha htM]
      exact hAt.2
  · rintro ⟨s, hsi, hno⟩
    obtain ⟨M2, -, h⟩ := hlate i s hsi 0
    refine h2 M2 fun M hM => ⟨Or.inl ⟨s, (h M hM).2⟩,
      (bef_iff (hreg M).1 (hreg M).2.1 hp hq).2 ⟨s, (h M hM).2, fun t ht htq => ?_⟩⟩
    have htM : t ≤ Ray.endTime dWin X M := ht.trans (h M hM).1
    exact hno t ht ⟨⟨M, htM⟩, by rw [atPoint_disk hc ha htM]; exact htq⟩

/-! ### The statement -/

/-- **Node 35.1, piece 4.** Which of two escaping labels is visited first is read from their
branches. -/
theorem read351 (h32_2 : type_of% @IGBlueprint.n32_2) (h34_5 : type_of% @IGBlueprint.n34_5)
    {Ω : Type} [MeasurableSpace Ω] {a : ℂ} {R m θ : ℝ} {P : Measure Ω} {z w : ℕ → ℂ}
    {A B : View351 a R Ω} (d : Pair351 P m θ z w A B) :
    ∃ φ : (ℕ → OpenPath) → ℕ → ℕ → Prop, ∀ C : View351 a R Ω, Law351 P m θ z w C →
      ∀ᵐ x ∂P, ∀ i j, i ≠ j → Outer351 a R (C.sample.additional w x) i →
        Outer351 a R (C.sample.additional w x) j →
        ((∃ t, At351 a R w (C.growth x) i t) ∨ (∃ t, At351 a R w (C.growth x) j t)) →
        (φ (C.sample.additional w x) i j ↔ first351 a R w (C.growth x) i j) := by
  have hR : 0 < R := d.radius
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  -- the windows at the labels
  obtain ⟨hmean, -, -, hsame⟩ := d.l.1
  obtain ⟨hGr, htop, hcon, hharm⟩ := hmean
  have hpe : points (ext351 a R) = {v : ℂ | R < ‖v - a‖} :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).interior_eq
  have hw : ∀ l, R < ‖w l - a‖ := fun l => by
    have h : w l ∈ points (ext351 a R) := (hsame.2.2.2.2 l).1
    rwa [hpe] at h
  set U : ℕ → Window := fun l => around (ext351 a R) (w l) with hUd
  have hptU : ∀ l u, u ∈ points (U l) ↔ R < ‖u + w l - a‖ := by
    intro l u
    have h : points (win {u | u + w l ∈ points (ext351 a R)})
        = {u | u + w l ∈ points (ext351 a R)} :=
      ((ext351 a R).isOpen.preimage (continuous_id.add continuous_const)).interior_eq
    simp only [hUd, around]
    rw [if_neg htop, h, mem_setOf_eq, hpe]
    rfl
  set s2 := Seed.flow 2 0 0 with hs2
  have hpd : ∀ l, properData (U l) (fun _ => m + θ * s2.σ) := fun l =>
    (extra_law A.sample d.l.1 l).1
  have hexU : ∀ l, Exhausts (U l) (exhauster (U l)) := fun l =>
    exhausts_of (hpd l).2.1 (hpd l).2.2.1
  -- the plane
  set zz : ℕ → ℂ := fun l => (w l - a)/R with hzz
  have hzzinj : Function.Injective zz := fun i j h => by
    have h' := (div_left_inj' hR').1 h
    exact d.distinct (by linear_combination h')
  have hk2 : flowing 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).1
  have hgood2 : s2.good := PlaneTurn.flow_good hk2
  have hrs : 0 < s2.r := N21_2.seed_r_pos hgood2
  have hper : s2.r = period 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).2.2.1
  set Pl : Measure PlaneField := (Background.plane (period 2)).law with hPl
  haveI : IsProbabilityMeasure Pl := by
    have hlaw : Pl = (wpField s2.r).map ModField.rep := by
      rw [hPl, ← hper]
      exact N28_3.plane_background_law hgood2
    haveI : IsProbabilityMeasure (wpField s2.r) := (N21_2.wpField_isWP s2 hgood2).1
    rw [hlaw]
    exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hrs).aemeasurable).2
      inferInstance
  obtain ⟨zs, hzd, hzi, hze⟩ := exists_seeds hzzinj
  obtain ⟨L, X, hL, hXD, horder⟩ := entrance_order h32_2 h34_5 zs ⟨hzd, hzi⟩ (fun l => 2*l)
    (fun i j h => by
      change 2*i = 2*j at h
      omega)
  set p := ordinaryInversion 2 with hpdef
  have hp : p.good := good_inversion
  have hpr : p.r = s2.r := inversion_r
  have hσ : p.σ = -s2.σ := inversion_sigma
  set D : PlaneField → WPField p.r :=
    fun x => invertedField p (reduceField p.r (moveField ⊤ 0 0 x)) with hD
  set F : PlaneField → PlaneField := fun x => (reduceField p.r (moveField ⊤ 0 0 x)).rep with hF
  have hXm : AEMeasurable X Pl := hXD.1.fst
  have hmove : ∀ x : PlaneField, moveField ⊤ 0 0 x = x := N34_3.moveField_zero_zero
  have hFx : ∀ x, reduceField p.r (F x) = reduceField p.r x := fun x => by
    simp only [hF, hmove]
    exact reduce_rep (N21_2.seed_r_pos hp) _
  have hinv : ∀ᵐ x ∂Pl, reduceField p.r (restrictField deletedPlane (D x).rep)
      = reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(F x))) := by
    have hlawr : Pl.map (reduceField p.r) = wpField p.r := by
      have hlaw : Pl = (wpField s2.r).map ModField.rep := by
        rw [hPl, ← hper]
        exact N28_3.plane_background_law hgood2
      rw [hlaw, hpr, Measure.map_map (show Measurable (reduceField (U := ⊤) s2.r) from
        fun _ h => h) (N21_2.measurable_rep hrs)]
      have : (reduceField (U := ⊤) s2.r ∘ ModField.rep) = id := funext (reduce_rep hrs)
      rw [this, Measure.map_id]
    have h := ae_inverted p hp
    rw [← hlawr] at h
    have hred : Measurable (reduceField (U := (⊤ : IGBlueprint.Window)) p.r) := fun _ h => h
    filter_upwards [ae_of_ae_map hred.aemeasurable h] with x hx
    simp only [hD, hF, hmove]
    exact hx
  have hXq : ∀ᵐ q ∂entrance p, q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0) := by
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    filter_upwards [hgen, entrance_planeCont p hp] with q hg hc
    exact ⟨hc, (hg 0).1⟩
  have hXP : ∀ᵐ x ∂Pl, X x ∈ N20_0.planeCont ∧ Tendsto (X x).η atBot (𝓝 0) := by
    have h := hXq
    rw [← hXD.2] at h
    exact ae_of_ae_map hXD.1 h
  have hXr : ∀ᵐ x ∂Pl, Continuous (X x).η ∧ Tendsto (X x).η atBot (𝓝 0) :=
    hXP.mono fun x hx => ⟨hx.1.1.2, hx.2⟩
  -- the pairs of labels with a distance from the disk
  set gap : ℕ → ℝ := fun l => ‖w l - a‖ - R with hgapd
  have hgap : ∀ l, 0 < gap l := fun l => sub_pos.2 (hw l)
  set lab : ℕ × ℕ × ℕ → Bool → ℕ := fun q b => cond b q.1 q.2.1 with hlab
  set δ : ℕ × ℕ × ℕ → ℝ := fun q => min (gap q.1) (gap q.2.1) / ((q.2.2:ℝ)+3) with hδd
  have hδ : ∀ q, 0 < δ q := fun q => div_pos (lt_min (hgap _) (hgap _)) (by positivity)
  have hδg : ∀ q b, R + 2 * δ q < ‖w (lab q b) - a‖ := by
    intro q b
    have h1 : min (gap q.1) (gap q.2.1) ≤ gap (lab q b) := by
      cases b
      · exact min_le_right _ _
      · exact min_le_left _ _
    have h2 : δ q ≤ gap (lab q b) / 3 :=
      div_le_div₀ (hgap _).le h1 (by norm_num) (by
        have : (0:ℝ) ≤ q.2.2 := Nat.cast_nonneg _
        linarith)
    have h3 := hgap (lab q b)
    have h4 : gap (lab q b) = ‖w (lab q b) - a‖ - R := rfl
    linarith
  set V : ℕ × ℕ × ℕ → Bool → ℕ → Window :=
    fun q b => exhauster (far351 a (R + δ q) (w (lab q b))) with hVd
  have hexV : ∀ q b, Exhausts (far351 a (R + δ q) (w (lab q b))) (V q b) := fun q b =>
    far_exhausts (by linarith [hδ q]) (by linarith [hδ q, hδg q b])
  have hVU : ∀ q b k, closure (points (V q b k)) ⊆ points (U (lab q b)) := by
    intro q b k u hu
    have h : u ∈ points (far351 a (R + δ q) (w (lab q b))) := ((hexV q b).1 k).1.2.2.2 hu
    rw [points_far] at h
    refine (hptU _ u).2 (lt_trans ?_ h)
    linarith [hδ q]
  have hVfar : ∀ q b k, ∀ u ∈ points (V q b k), R + δ q < ‖u + w (lab q b) - a‖ := by
    intro q b k u hu
    have h : u ∈ points (far351 a (R + δ q) (w (lab q b))) :=
      ((hexV q b).1 k).1.2.2.2 (subset_closure hu)
    rwa [points_far] at h
  have hVexit : ∀ q b k, exitWindow (V q b k) (U (lab q b)) := fun q b k =>
    ⟨((hexV q b).1 k).1.1, ((hexV q b).1 k).1.2.1, ((hexV q b).1 k).1.2.2.1, hVU q b k⟩
  have hbr := fun q b k => branch_window (U (lab q b)) (fun _ => m + θ * s2.σ) (hpd _)
    (V q b k) (V q b (k+1)) (hVexit q b k) (hVexit q b (k+1)) ((hexV q b).1 k).2
  choose G hGm hGlevel hGent hGplane using hbr
  have hN : ∀ q b k, ∃ N, insideCompactly (V q b (k+1)) (exhauster (U (lab q b)) N) := by
    intro q b k
    have hcpt := (hVexit q b (k+1)).2.2.1
    obtain ⟨n0, hn0⟩ := late_window (hexU (lab q b)) hcpt (hVU q b (k+1))
    exact ⟨n0, hcpt, hn0 n0 le_rfl⟩
  choose N hN using hN
  have h0V : ∀ q b k, 0 ∈ points (V q b k) := fun q b k => ((hexV q b).1 k).1.1
  have hVN : ∀ q b k, points (V q b k) ⊆ points (exhauster (U (lab q b)) (N q b k)) :=
    fun q b k u hu => (hN q b k).2 (subset_closure
      (((hexV q b).1 k).2.2 (subset_closure hu)))
  -- the recovery on the plane
  set ρ : ℕ × ℕ × ℕ → ℝ := fun q => 1 + 2 * δ q / R with hρ
  set Ob : ∀ q b, PlaneField → ℕ → Curve :=
    fun q b x k => planeB R (zz (lab q b)) (G q b k) x with hOb
  have hObm : ∀ q b, Measurable (Ob q b) := fun q b =>
    measurable_pi_iff.2 fun k => measurable_planeB hR.ne' _ (hGm q b k)
  have hpl : ∀ q b, ∀ᵐ x ∂Pl, ∃ e : PlaneRay, e ∈ planeCont ∧ (∀ T, e.canonicalTo T) ∧
      e.generated ∧ (∀ n, L x (2 * lab q b) n = e.exitRay (exhauster ⊤ n)) ∧
      ∀ k, Ob q b x k = e.exitPath (shrink R (V q b k)) := by
    intro q b
    have hY := hL (2 * lab q b)
    rw [hze] at hY
    exact plane_branch hR hY (V q b) (fun k => V q b (k+1)) (h0V q b)
      (fun k => (hVexit q b k).2.2.1) (G q b) (fun k => hGplane q b k)
  have hzz0 : ∀ l, (zz l)⁻¹ ≠ 0 := fun l =>
    inv_ne_zero (div_ne_zero (norm_pos_iff.1 (hR.trans (hw l))) hR')
  have hrec : ∀ q : ℕ × ℕ × ℕ, q.1 ≠ q.2.1 →
      ∃ H : (ℕ → Curve) × (ℕ → Curve) → Bool, Measurable H ∧
      ∀ᵐ x ∂Pl, ((∃ s, (X x).η s = (zz q.1)⁻¹) ∨ ∃ s, (X x).η s = (zz q.2.1)⁻¹) →
        (Ob q true x, Ob q false x) ∈
          {y : (ℕ → Curve) × (ℕ → Curve) |
            Away y.1 (zz q.1) (ρ q) ∧ Away y.2 (zz q.2.1) (ρ q)} →
        (H (Ob q true x, Ob q false x) = true ↔
          Bef (X x).η (zz q.1)⁻¹ (zz q.2.1)⁻¹) := by
    intro q hq
    refine recover_bef hXm (hzz0 _) (hzz0 _) ((hObm q true).prodMk (hObm q false))
      (((measurableSet_away _ _).preimage measurable_fst).inter
        ((measurableSet_away _ _).preimage measurable_snd)) ?_ hXr
    refine ⟨fun x => (∃ e : PlaneRay, e ∈ planeCont ∧ (∀ T, e.canonicalTo T) ∧
        e.generated ∧ (∀ n, L x (2 * q.1) n = e.exitRay (exhauster ⊤ n)) ∧
        ∀ k, Ob q true x k = e.exitPath (shrink R (V q true k))) ∧
      (∃ e : PlaneRay, e ∈ planeCont ∧ (∀ T, e.canonicalTo T) ∧
        e.generated ∧ (∀ n, L x (2 * q.2.1) n = e.exitRay (exhauster ⊤ n)) ∧
        ∀ k, Ob q false x k = e.exitPath (shrink R (V q false k))) ∧
      ∀ i j : ℕ, i ≠ j →
        (((∃ s, (X x).η s = (zs (2*i))⁻¹) ∨ ∃ s, (X x).η s = (zs (2*j))⁻¹) →
          (port 2 (π/2) zs (L x) (2*i) (2*j) = 0 ↔
            ∃ s, (X x).η s = (zs (2*i))⁻¹ ∧ ∀ t ≤ s, (X x).η t ≠ (zs (2*j))⁻¹)), ?_, ?_⟩
    · filter_upwards [hpl q true, hpl q false, horder] with x h1 h2 h3
      exact ⟨h1, h2, fun i j hij => (h3 i j hij).2⟩
    · rintro x y ⟨⟨e1, c1, can1, g1, s1, o1⟩, ⟨f1, c1', can1', g1', s1', o1'⟩, ox⟩
        ⟨⟨e2, c2, can2, g2, s2', o2⟩, ⟨f2, c2', can2', g2', s2'', o2'⟩, oy⟩ hS hxy hvx hvy
      have hxy1 : Ob q true x = Ob q true y := (Prod.ext_iff.1 hxy).1
      have hxy2 : Ob q false x = Ob q false y := (Prod.ext_iff.1 hxy).2
      have ha1 : Away (fun k => e1.exitPath (shrink R (V q true k))) (zz q.1) (ρ q) := by
        have h := hS.1
        change Away (Ob q true x) (zz q.1) (ρ q) at h
        rwa [show Ob q true x = fun k => e1.exitPath (shrink R (V q true k)) from
          funext o1] at h
      have ha2 : Away (fun k => f1.exitPath (shrink R (V q false k))) (zz q.2.1) (ρ q) := by
        have h := hS.2
        change Away (Ob q false x) (zz q.2.1) (ρ q) at h
        rwa [show Ob q false x = fun k => f1.exitPath (shrink R (V q false k)) from
          funext o1'] at h
      have hst1 := branch_stays hR (hδ q) (a := a) (w := w q.1) (zz := zz q.1) rfl
        (hδg q true) (hexV q true) g1 ha1
      have hst2 := branch_stays hR (hδ q) (a := a) (w := w q.2.1) (zz := zz q.2.1) rfl
        (hδg q false) (hexV q false) g1' ha2
      have he1 := same_of_exitPaths c1 c2 can1 can2 (fun k => shrink R (V q true k)) hst1
        (fun k => by rw [← o1 k, ← o2 k, hxy1])
      have he2 := same_of_exitPaths c1' c2' can1' can2' (fun k => shrink R (V q false k)) hst2
        (fun k => by rw [← o1' k, ← o2' k, hxy2])
      obtain ⟨n, hn⟩ := he2.2
      have hport : port 2 (π/2) zs (L y) (2*q.1) (2*q.2.1)
          = port 2 (π/2) zs (L x) (2*q.1) (2*q.2.1) :=
        port_of_same 2 (π/2) zs (L x) (L y) (2*q.1) (2*q.2.1) e1 e2 f1 f2 s1 s2' s1' s2''
          he1.1 n he2.1 hn
      have hox := ox q.1 q.2.1 hq
      have hoy := oy q.1 q.2.1 hq
      rw [hze, hze] at hox hoy
      rw [← hox hvx, ← hoy hvy, hport]
  have hH : ∀ q : ℕ × ℕ × ℕ, ∃ H : (ℕ → Curve) × (ℕ → Curve) → Bool, Measurable H ∧
      (q.1 ≠ q.2.1 →
      ∀ᵐ x ∂Pl, ((∃ s, (X x).η s = (zz q.1)⁻¹) ∨ ∃ s, (X x).η s = (zz q.2.1)⁻¹) →
        Away (Ob q true x) (zz q.1) (ρ q) → Away (Ob q false x) (zz q.2.1) (ρ q) →
        (H (Ob q true x, Ob q false x) = true ↔
          Bef (X x).η (zz q.1)⁻¹ (zz q.2.1)⁻¹)) := by
    intro q
    by_cases hq : q.1 = q.2.1
    · exact ⟨fun _ => true, measurable_const, fun h => absurd hq h⟩
    obtain ⟨H, hHm, h⟩ := hrec q hq
    refine ⟨H, hHm, fun _ => ?_⟩
    filter_upwards [h] with x hx hv h1 h2
    exact hx hv ⟨h1, h2⟩
  choose H hHm hH using hH
  -- the reading
  refine ⟨fun Y i j => ∃ n : ℕ,
    Away (fun k => readB R (w i) (N (i,j,n) true k) (V (i,j,n) true k) (Y i)) (zz i)
      (ρ (i,j,n)) ∧
    Away (fun k => readB R (w j) (N (i,j,n) false k) (V (i,j,n) false k) (Y j)) (zz j)
      (ρ (i,j,n)) ∧
    H (i,j,n) (fun k => readB R (w i) (N (i,j,n) true k) (V (i,j,n) true k) (Y i),
      fun k => readB R (w j) (N (i,j,n) false k) (V (i,j,n) false k) (Y j)) = true,
    fun C hC => ?_⟩
  have hv := hC.1
  have hlaw := hC.2.1
  -- the windows of the disk
  set c0 : ℝ := shift351 θ - m with hc0
  have hex := exhausts_disk
  have hdisk : ∀ M : ℕ, ∃ Aw : Window, Aw ≤ dWin ∧
      closure (points (exhauster dWin M)) ⊆ points Aw ∧
      ∀ Mset : Set (PlaneCode × Fld Aw), MeasurableSet Mset →
        (∀ᵐ q ∂entrance p, ∀ (j : ℤ) (g : PlaneField), reduceField p.r g = q.2 →
          (encodePlane ((liftRay q.1 j).exitRay (exhauster dWin M)), restrictDist Aw g)
            ∈ Mset) →
        ∀ J : Measure (ExitPair dWin), ExitPrescription p (fun _ => c0) (exhauster dWin M) J →
          ∀ᵐ x ∂J, (encodePlane x.1, restrictDist Aw x.2) ∈ Mset := fun M =>
    disk_of_plane p hp dWin (exhauster dWin M) (fun _ => c0) (properData_disk c0) (hex.1 M).1
  choose Aw hAd hAV htr using hdisk
  have hn := n22_1 p dWin (fun _ => c0) hp (properData_disk c0)
  have hmax : Maximal p dWin (fun _ => c0) (exhauster dWin) (maximal p dWin (fun _ => c0)) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have hpres : ∀ M, ExitPrescription p (fun _ => c0) (exhauster dWin M)
      (exitJoint p (fun _ => c0) (exhauster dWin M) dWin) :=
    fun M => Classical.epsilon_spec (hn.1 _ (hex.1 M).1).1.exists
  set cc := shift351 θ + θ * s2.σ with hcc
  set T : ∀ (q : ℕ × ℕ × ℕ) (b : Bool) (k M : ℕ), Fld (Aw M) → ModField (V q b (k+1)) s2.r :=
    fun q b k M => localOf s2.r (Aw M) (V q b (k+1)) (toDisk a R (w (lab q b))) cc with hT
  have hOfar : ∀ q b k, ∀ u ∈ points (V q b k), R < ‖u + w (lab q b) - a‖ :=
    fun q b k u hu => lt_trans (by linarith [hδ q]) (hVfar q b k u hu)
  have hdf := fun q b k => toDisk_facts (a := a) (w := w (lab q b)) hR (hOfar q b (k+1))
  have hM0 : ∀ q : ℕ × ℕ × ℕ, ∃ M0, ∀ M, M0 ≤ M →
      closedBall (0:ℂ) (R/(R+δ q)) ⊆ points (exhauster dWin M) := by
    intro q
    refine late_window hex (isCompact_closedBall _ _) fun u hu => ?_
    rw [points_dWin_ball, mem_ball_zero_iff]
    refine lt_of_le_of_lt (mem_closedBall_zero_iff.1 hu) ?_
    rw [div_lt_one (by linarith [hδ q])]
    linarith [hδ q]
  choose M0 hM0 using hM0
  have hOA : ∀ q b k M, M0 q ≤ M →
      MapsTo (toDisk a R (w (lab q b))) (points (V q b (k+1))) (points (Aw M)) := by
    intro q b k M hM u hu
    refine hAV M (subset_closure (hM0 q M hM ?_))
    have h := hVfar q b (k+1) u hu
    have hpos : 0 < R + δ q := by linarith [hδ q]
    rw [mem_closedBall_zero_iff, toDisk, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    exact div_le_div_of_nonneg_left hR.le hpos h.le
  have hTm : ∀ q b k M, M0 q ≤ M → Measurable (T q b k M) := fun q b k M hM =>
    measurable_localOf _ _ (hdf q b k).1 (hdf q b k).2.1 (hOA q b k M hM)
  set Bd : ∀ q b M, Fld (Aw M) → ℕ → Curve :=
    fun q b M h k => (G q b k (T q b k M h)).map (dilation R⁻¹) with hBd
  have hBdm : ∀ q b M, M0 q ≤ M → Measurable (Bd q b M) := fun q b M hM =>
    measurable_pi_iff.2 fun k =>
      (N61_1.measurable_cmap (N61_1.continuous_dilation (inv_ne_zero hR.ne'))).comp
        ((hGm q b k).comp (hTm q b k M hM))
  -- the good set of a level
  set Good : ∀ q M, Set (PlaneCode × Fld (Aw M)) := fun q M =>
    {y | Away (Bd q true M y.2) (zz q.1) (ρ q) → Away (Bd q false M y.2) (zz q.2.1) (ρ q) →
      ((∃ s, (decodePlane y.1).η s = (zz q.1)⁻¹) ∨
        ∃ s, (decodePlane y.1).η s = (zz q.2.1)⁻¹) →
      Continuous (decodePlane y.1).η → Tendsto (decodePlane y.1).η atBot (𝓝 0) →
      (H q (Bd q true M y.2, Bd q false M y.2) = true ↔
        Bef (decodePlane y.1).η (zz q.1)⁻¹ (zz q.2.1)⁻¹)} with hGoodd
  have hgoodae : ∀ q : ℕ × ℕ × ℕ, q.1 ≠ q.2.1 → ∀ M, M0 q ≤ M →
      ∀ᵐ y ∂maximal p dWin (fun _ => c0), (encodePlane (y.1 M), restrictDist (Aw M) y.2)
        ∈ Good q M ∧ y.1 M ∈ N20_0.planeCont := by
    intro q hq M hM
    -- a measurable set inside the good set
    set G0 : Set (PlaneCode × Fld (Aw M)) := {y |
      Away (Bd q true M y.2) (zz q.1) (ρ q) → Away (Bd q false M y.2) (zz q.2.1) (ρ q) →
      ((∃ r : ℚ, Passed (decodePlane y.1).η (zz q.1)⁻¹ r) ∨
        ∃ r : ℚ, Passed (decodePlane y.1).η (zz q.2.1)⁻¹ r) →
      (H q (Bd q true M y.2, Bd q false M y.2) = true ↔
        Bef (decodePlane y.1).η (zz q.1)⁻¹ (zz q.2.1)⁻¹)} with hG0
    have hG0m : MeasurableSet G0 := by
      have hη : ∀ t : ℝ, Measurable fun y : PlaneCode × Fld (Aw M) => (decodePlane y.1).η t :=
        fun t => (measurable_code_eta t).comp measurable_fst
      have h1 : MeasurableSet {y : PlaneCode × Fld (Aw M) |
          Away (Bd q true M y.2) (zz q.1) (ρ q)} :=
        (measurableSet_away _ _).preimage ((hBdm q true M hM).comp measurable_snd)
      have h2 : MeasurableSet {y : PlaneCode × Fld (Aw M) |
          Away (Bd q false M y.2) (zz q.2.1) (ρ q)} :=
        (measurableSet_away _ _).preimage ((hBdm q false M hM).comp measurable_snd)
      have h3 := (measurableSet_visits hη (zz q.1)⁻¹).union
        (measurableSet_visits hη (zz q.2.1)⁻¹)
      have h4 : MeasurableSet {y : PlaneCode × Fld (Aw M) |
          H q (Bd q true M y.2, Bd q false M y.2) = true} :=
        ((hHm q).comp (((hBdm q true M hM).comp measurable_snd).prodMk
          ((hBdm q false M hM).comp measurable_snd))) (measurableSet_singleton true)
      have h5 := measurableSet_bef hη (zz q.1)⁻¹ (zz q.2.1)⁻¹
      have e : G0 = {y | Away (Bd q true M y.2) (zz q.1) (ρ q)}ᶜ ∪
          ({y | Away (Bd q false M y.2) (zz q.2.1) (ρ q)}ᶜ ∪
          (({y | ∃ r : ℚ, Passed (decodePlane y.1).η (zz q.1)⁻¹ r} ∪
              {y | ∃ r : ℚ, Passed (decodePlane y.1).η (zz q.2.1)⁻¹ r})ᶜ ∪
            (({y | H q (Bd q true M y.2, Bd q false M y.2) = true} ∩
                {y | Bef (decodePlane y.1).η (zz q.1)⁻¹ (zz q.2.1)⁻¹}) ∪
              ({y | H q (Bd q true M y.2, Bd q false M y.2) = true}ᶜ ∩
                {y | Bef (decodePlane y.1).η (zz q.1)⁻¹ (zz q.2.1)⁻¹}ᶜ)))) := by
        ext y
        simp only [hG0, mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff]
        tauto
      rw [e]
      exact h1.compl.union (h2.compl.union (h3.compl.union
        ((h4.inter h5).union (h4.compl.inter h5.compl))))
    -- on the plane
    have hplane : ∀ᵐ x ∂Pl, (encodePlane (X x), restrictDist (Aw M) (D x).rep) ∈ G0 := by
      filter_upwards [hH q hq, hinv, hXP] with x h1 h2 h3
      have hloc : ∀ b k, T q b k M (restrictDist (Aw M) (D x).rep)
          = reduceField s2.r (restrictField (V q b (k+1)) (blow R (zz (lab q b)) x)) := by
        intro b k
        refine plane_local hR (σ := p.σ) ?_ (hOfar q b (k+1)) (hOA q b k M hM) (D x).rep (F x) x
          (by rw [← hpr]; exact hFx x) (by rw [← hpr]; exact h2)
        have hsf : s2.σ = chi 2 := rfl
        rw [hσ, hcc]
        unfold shift351
        rw [hsf]
        ring
      have hB : ∀ b, Bd q b M (restrictDist (Aw M) (D x).rep) = Ob q b x := fun b =>
        funext fun k => by
          simp only [hBd, hOb, planeB, hloc]
          rfl
      intro ha1 ha2 hvis
      rw [hB] at ha1 ha2
      rw [hB, hB]
      rw [decodePlane_encode h3.1] at hvis ⊢
      rw [passed_exists h3.1.1.2 h3.2 (hzz0 _), passed_exists h3.1.1.2 h3.2 (hzz0 _)] at hvis
      exact h1 hvis ha1 ha2
    have hentr : ∀ᵐ x ∂entrance p, (encodePlane x.1, restrictDist (Aw M) x.2.rep) ∈ G0 := by
      have hm : Measurable (fun x : PlaneRay × WPField p.r =>
          (encodePlane x.1, restrictDist (Aw M) x.2.rep)) :=
        (N21_2.measurable_encodePlane.comp measurable_fst).prodMk
          ((measurable_restrictTop (Aw M)).comp
            ((N21_2.measurable_rep (N21_2.seed_r_pos hp)).comp measurable_snd))
      rw [← hXD.2, ae_map_iff hXD.1 (hG0m.preimage hm)]
      exact hplane
    have hJ := htr M _ hG0m (by
      filter_upwards [hentr, hXq] with x hx hxc j g hg
      have hTg : ∀ b k, T q b k M (restrictDist (Aw M) g)
          = T q b k M (restrictDist (Aw M) x.2.rep) := by
        intro b k
        refine localOf_congr _ _ (hdf q b k).1 (hdf q b k).2.1 (hOA q b k M hM) ?_
        rw [← restrictQuot_reduce, ← restrictQuot_reduce]
        congr 1
        rw [← hpr]
        exact hg.trans (reduce_rep (N21_2.seed_r_pos hp) x.2).symm
      have hB : ∀ b, Bd q b M (restrictDist (Aw M) g)
          = Bd q b M (restrictDist (Aw M) x.2.rep) := fun b => funext fun k => by
        simp only [hBd, hTg]
      have hec : liftRay x.1 j ∈ N20_0.planeCont := liftRay_cont hxc.1 j
      have he0 : Tendsto (liftRay x.1 j).η atBot (𝓝 0) := hxc.2
      set y := (liftRay x.1 j).exitRay (exhauster dWin M) with hy
      have hyc : y ∈ N20_0.planeCont := N27_5.exitRay_mem_planeCont hec _
      set τ := (liftRay x.1 j).exitTime (exhauster dWin M) with hτ
      have hyη : y.η = fun t => x.1.η (min τ t) := rfl
      have hy0 : Tendsto y.η atBot (𝓝 0) := tendsto_absolute he0 _
      intro ha1 ha2 hvis
      dsimp only at ha1 ha2
      rw [hB] at ha1 ha2
      dsimp only
      rw [hB, hB]
      rw [decodePlane_encode hyc] at hvis ⊢
      rw [passed_exists hyc.1.2 hy0 (hzz0 _), passed_exists hyc.1.2 hy0 (hzz0 _), hyη] at hvis
      have hvis' : (∃ s, x.1.η s = (zz q.1)⁻¹) ∨ ∃ s, x.1.η s = (zz q.2.1)⁻¹ :=
        hvis.imp (fun ⟨s, hs⟩ => ⟨min τ s, hs⟩) (fun ⟨s, hs⟩ => ⟨min τ s, hs⟩)
      have h := hx ha1 ha2 (by
        dsimp only
        rw [decodePlane_encode hxc.1, passed_exists hxc.1.1.2 hxc.2 (hzz0 _),
          passed_exists hxc.1.1.2 hxc.2 (hzz0 _)]
        exact hvis')
      dsimp only at h
      rw [decodePlane_encode hxc.1] at h
      rw [h, bef_iff hyc.1.2 hy0 (hzz0 _) (hzz0 _), bef_iff hxc.1.1.2 hxc.2 (hzz0 _) (hzz0 _),
        hyη]
      exact (before_stop hvis).symm) _ (hpres M)
    have hreg : ∀ᵐ x ∂exitJoint p (fun _ => c0) (exhauster dWin M) dWin,
        (encodePlane x.1, restrictDist (Aw M) x.2) ∈ Good q M ∧ x.1 ∈ N20_0.planeCont := by
      filter_upwards [hJ, N22_1.exit_continuous (hpres M)] with y h1 h3
      refine ⟨fun ha1 ha2 hvis hc h0 => h1 ha1 ha2 ?_, h3⟩
      exact hvis.imp (passed_exists hc h0 (hzz0 _)).2 (passed_exists hc h0 (hzz0 _)).2
    rw [← (hlevel M).2] at hreg
    exact ae_of_ae_map (hlevel M).1 hreg
  have hview : ∀ᵐ x ∂P, ∀ q : ℕ × ℕ × ℕ, q.1 ≠ q.2.1 → ∀ M, M0 q ≤ M →
      (encodePlane (C.growth x M), restrictDist (Aw M) (C.disk x)) ∈ Good q M ∧
      C.growth x M ∈ N20_0.planeCont := by
    refine ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun hq => ?_
    refine ae_all_iff.2 fun M => eventually_imp_distrib_left.2 fun hM => ?_
    have h := hgoodae q hq M hM
    rw [← hlaw.2] at h
    exact ae_of_ae_map hlaw.1 h
  -- the branches of the view
  have hGview : ∀ q b k, ∀ᵐ x ∂P,
      (C.sample.extra x (lab q b) (N q b k)).exitPath (V q b k) =
        G q b k (reduceField s2.r (restrictField (V q b (k+1))
          (moveField (U (lab q b)) (w (lab q b)) (θ * s2.σ) (C.sample.field x)))) := by
    intro q b k
    have h := hGlevel q b k (N q b k) (hN q b k)
    have hl := (extra_law C.sample hv (lab q b)).2
    change HasLawOn P _ (maximal s2 (U (lab q b)) (fun _ => m + θ * s2.σ)) at hl
    rw [← hl.2] at h
    exact ae_of_ae_map hl.1 h
  have hex_reg : ∀ l, ∀ᵐ x ∂P, ∀ n, (C.sample.extra x l n).stoppedAt (exhauster (U l) n) ∧
      (C.sample.extra x l n).admissibleTo
        ((C.sample.extra x l n).exitTime (exhauster (U l) n)) := fun l => by
    have hl := (extra_law C.sample hv l).2
    change HasLawOn P _ (maximal s2 (U l) (fun _ => m + θ * s2.σ)) at hl
    exact stop_regular hgood2 (hpd l) (hexU l) hl
  filter_upwards [hview, stop_regular hp (properData_disk c0) hex hlaw, growth_regular hlaw,
    hC.2.2, ae_all_iff.2 fun q => ae_all_iff.2 fun b => ae_all_iff.2 fun k => hGview q b k,
    ae_all_iff.2 hex_reg] with x hx hgrow hreg hrel hG hxe i j hij hOi hOj hvis
  have hcons := hreg.1
  set Y := C.sample.additional w x with hY
  -- the observed branches
  have hobs : ∀ q b k,
      readB R (w (lab q b)) (N q b k) (V q b k) (Y (lab q b))
        = ((C.sample.extra x (lab q b) (N q b k)).exitPath (V q b k)).map (dilation R⁻¹) ∧
      (C.sample.extra x (lab q b) (N q b k)).exitTime (V q b k)
        ≤ (C.sample.extra x (lab q b) (N q b k)).exitTime
            (exhauster (U (lab q b)) (N q b k)) := by
    intro q b k
    have hr := hxe (lab q b) (N q b k)
    have hf := stopped_facts hr.1 hr.2
    exact readB_eq (e := C.sample.extra x (lab q b) (N q b k)) (Y := Y (lab q b)) rfl
      (h0V q b k) ((hexU (lab q b)).1 (N q b k)).1.1 (hVN q b k) hf.1 hf.2.1 hf.2.2.1
  have hdiskB : ∀ q b M, M0 q ≤ M →
      (fun k => readB R (w (lab q b)) (N q b k) (V q b k) (Y (lab q b)))
        = Bd q b M (restrictDist (Aw M) (C.disk x)) := by
    intro q b M hM
    funext k
    have hext : ∀ v : ℂ, R < ‖v-a‖ → v ∈ points (ext351 a R) := fun v hv => by
      rw [hpe]; exact hv
    have hOU : V q b (k+1) ≤ U (lab q b) := fun u hu => hVU q b (k+1) (subset_closure hu)
    have hloc : T q b k M (restrictDist (Aw M) (C.disk x))
        = reduceField s2.r (restrictField (V q b (k+1))
            (moveField (U (lab q b)) (w (lab q b)) (θ * s2.σ) (C.sample.field x))) :=
      disk_local (a := a) (R := R) hR (U := U (lab q b)) (A := Aw M) (O := V q b (k+1))
        (w := w (lab q b)) (r := s2.r) (s := shift351 θ) (c := θ * s2.σ) hext (hAd M) hOU
        (fun u hu => hext _ ((hptU _ u).1 hu)) (hOfar q b (k+1)) (hOA q b k M hM)
        (C.sample.field x) (C.disk x) hrel
    rw [(hobs q b k).1, hG q b k]
    simp only [hBd, hloc]
  -- the growth
  have hpz : ∀ l, push351 a R (w l) = (zz l)⁻¹ := fun l => by
    simp only [push351, hzz, inv_div]
  have hne : ∀ l, push351 a R (w l) ≠ 0 := fun l => by
    rw [hpz]
    exact hzz0 l
  have haway : ∀ q : ℕ × ℕ × ℕ, ∀ b : Bool, ∀ δ0 : ℝ, 2 * δ q ≤ δ0 →
      (∀ n, ∀ v ∈ (Y (lab q b) n).finiteTrace, R + δ0 ≤ ‖v - a‖) →
      Away (fun k => readB R (w (lab q b)) (N q b k) (V q b k) (Y (lab q b)))
        (zz (lab q b)) (ρ q) := by
    intro q b δ0 hδ0 hout k u hu
    change u ∈ (readB R (w (lab q b)) (N q b k) (V q b k) (Y (lab q b))).finiteTrace at hu
    rw [(hobs q b k).1] at hu
    obtain ⟨v, hv', rfl⟩ := finiteTrace_dilation (inv_ne_zero hR.ne') _ u hu
    have hr := hxe (lab q b) (N q b k)
    have hf := stopped_facts hr.1 hr.2
    have hvW : v ∈ ((C.sample.extra x (lab q b) (N q b k)).exitPath
        (exhauster (U (lab q b)) (N q b k))).finiteTrace := by
      change v ∈ ((C.sample.extra x (lab q b) (N q b k)).prefixTo _).finiteTrace at hv' ⊢
      rw [finiteTrace_prefix hf.1 hf.2.1] at hv' ⊢
      exact N21_3.trace_mono _ (hobs q b k).2 hv'
    have h := hout (N q b k) (v + w (lab q b)) (by
      change v + w (lab q b) ∈ (((C.sample.extra x (lab q b) (N q b k)).exitPath
        (exhauster (U (lab q b)) (N q b k))).map (translate (w (lab q b)))).finiteTrace
      rw [N8_2Cap.finiteTrace_translate]
      exact ⟨v, hvW, rfl⟩)
    have e1 : ((R⁻¹ : ℝ) : ℂ) * v + zz (lab q b) = (v + w (lab q b) - a) / R := by
      simp only [hzz]
      push_cast
      field_simp
      ring
    have e2 : ρ q * R = R + 2 * δ q := by
      simp only [hρ]
      field_simp
    rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, le_div_iff₀ hR, e2]
    linarith
  have hkey : i ≠ j → ∀ n M : ℕ, M0 (i,j,n) ≤ M →
      Away (fun k => readB R (w i) (N (i,j,n) true k) (V (i,j,n) true k) (Y i)) (zz i)
        (ρ (i,j,n)) →
      Away (fun k => readB R (w j) (N (i,j,n) false k) (V (i,j,n) false k) (Y j)) (zz j)
        (ρ (i,j,n)) →
      ((∃ s, (C.growth x M).η s = (zz i)⁻¹) ∨ ∃ s, (C.growth x M).η s = (zz j)⁻¹) →
      (H (i,j,n) (fun k => readB R (w i) (N (i,j,n) true k) (V (i,j,n) true k) (Y i),
          fun k => readB R (w j) (N (i,j,n) false k) (V (i,j,n) false k) (Y j)) = true ↔
        Bef (C.growth x M).η (zz i)⁻¹ (zz j)⁻¹) := by
    intro hij' n M hM h1 h2 hv'
    have e1 : (fun k => readB R (w i) (N (i,j,n) true k) (V (i,j,n) true k) (Y i))
        = Bd (i,j,n) true M (restrictDist (Aw M) (C.disk x)) := hdiskB (i,j,n) true M hM
    have e2 : (fun k => readB R (w j) (N (i,j,n) false k) (V (i,j,n) false k) (Y j))
        = Bd (i,j,n) false M (restrictDist (Aw M) (C.disk x)) := hdiskB (i,j,n) false M hM
    obtain ⟨hgood, hpc⟩ := hx (i,j,n) hij' M hM
    have hf := stopped_facts (hgrow M).1 (hgrow M).2
    rw [e1] at h1
    rw [e2] at h2
    rw [e1, e2]
    have h := hgood h1 h2
    dsimp only at h
    rw [decodePlane_encode hpc] at h
    exact h hv' hf.1 hf.2.1
  obtain ⟨δi, hδi, hOi⟩ := hOi
  obtain ⟨δj, hδj, hOj⟩ := hOj
  have hn3 : ∃ n : ℕ, 2 * δ (i,j,n) ≤ min δi δj := by
    have hm : 0 < min δi δj := lt_min hδi hδj
    set g := min (gap i) (gap j) with hg
    have hg0 : 0 < g := lt_min (hgap _) (hgap _)
    obtain ⟨n, hn'⟩ := exists_nat_ge (2 * g / min δi δj)
    refine ⟨n, ?_⟩
    have h := (div_le_iff₀ hm).1 hn'
    change 2 * (g / ((n:ℝ)+3)) ≤ min δi δj
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine first_iff hcons (fun M => (hgrow M).2) (fun M => (hgrow M).1) (hne i) (hne j) hvis ?_ ?_
  · rintro ⟨n, h1, h2, h3⟩ M1
    refine ⟨max M1 (M0 (i,j,n)), le_max_left _ _, fun hv' => ?_⟩
    rw [hpz, hpz] at hv' ⊢
    exact (hkey hij n _ (le_max_right _ _) h1 h2 hv').1 h3
  · intro M1 hall
    obtain ⟨n, hn3⟩ := hn3
    have h1 := haway (i,j,n) true (min δi δj) hn3
      (fun k v hv' => by linarith [hOi k v hv', min_le_left δi δj])
    have h2 := haway (i,j,n) false (min δi δj) hn3
      (fun k v hv' => by linarith [hOj k v hv', min_le_right δi δj])
    obtain ⟨hv', hb⟩ := hall (max M1 (M0 (i,j,n))) (le_max_left _ _)
    rw [hpz, hpz] at hv' hb
    exact ⟨n, h1, h2, (hkey hij n _ (le_max_right _ _) h1 h2 hv').2 hb⟩

end IGBlueprint.Lib.N35_1
