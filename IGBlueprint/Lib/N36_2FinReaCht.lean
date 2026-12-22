import IGBlueprint.Lib.N36_2FinReaHlf
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N34_5FinPrjGeo

/-!
# Node 36.2, step `RealizeStep`: one disk with a fixed chart

`lens_conf`: the coordinates of a disk. `near_chart`: for the field of the half-plane in the coordinates of a fixed disk, the curve from a
fixed point `x`, seen in the plane, is represented by the code of the plane field from a point of a dense list, for both colors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N34_5FinPrj (chartAt_pt points_window project_image)

variable {k : ℝ} {l : Lens} {z : ℂ}

/-- The chart of a disk at `z` in the plane. -/
def prj (l : Lens) (z ζ : ℂ) : ℂ := l.project ζ + z
/-- The argument of its derivative. -/
def arl (l : Lens) (ζ : ℂ) : ℝ := (l.liftMap ζ).im + l.argument ζ

theorem uns_eq (hk : 0 < k) (hv : l.valid) (hi : InjOn l.project H) (h : PlaneField) :
    l.unsigned k z h = pullAdd hWin (prj l z) (fun ζ => -chi k * arl l ζ) h := by
  obtain ⟨hL, hLi⟩ := N34_5FinDsk.lift_conf hv
  have hac := (N34_5FinDsk.arg_lens hv).1
  have hpd : DifferentiableOn ℂ l.project (points hWin) := Complex.differentiable_exp.comp_differentiableOn hL
  have hg1 : ContinuousOn (fun ζ => -chi k * arl l ζ) H :=
    continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn hL.continuousOn).add hac)
  have b1 : (Seed.flow k 0 0).A = 0 := (N34_5FinDsk.seed_flow k hk).1
  show pullAdd hWin l.project (fun ζ => 0 * (Seed.flow k 0 0).σ - ((Seed.flow k 0 0).A + (Seed.flow k 0 0).σ) * (l.liftMap ζ).im -
      (Seed.flow k 0 0).b * (l.liftMap ζ).re - (Seed.flow k 0 0).σ * l.argument ζ) (pullAdd ⊤ (fun w => w + z) (fun _ => 0) h) = _
  have h3 : (fun ζ => 0 * (Seed.flow k 0 0).σ - ((Seed.flow k 0 0).A + (Seed.flow k 0 0).σ) * (l.liftMap ζ).im -
      (Seed.flow k 0 0).b * (l.liftMap ζ).re - (Seed.flow k 0 0).σ * l.argument ζ) = fun ζ => -chi k * arl l ζ := by
    funext ζ
    rw [b1]
    show 0 * chi k - (0 + chi k) * (l.liftMap ζ).im - 0 * (l.liftMap ζ).re - chi k * l.argument ζ = _
    unfold arl; ring
  rw [h3, N4_6FieldCompose.pullAdd_comp (by fun_prop) (add_left_injective z).injOn (fun _ _ => mem_univ _) continuousOn_const
      hpd hi (fun _ _ => mem_univ _) hg1]
  simp only [zero_add]
  rfl

/-- **The coordinates of a disk.** -/
theorem lens_conf (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) :
    ∃ V : Window, points V = points (l.window z) ∧ Conf hWin V (prj l z) (Function.invFunOn (prj l z) (points hWin)) (arl l) := by
  obtain ⟨hL, hLi⟩ := N34_5FinDsk.lift_conf hv
  obtain ⟨hac, ha⟩ := N34_5FinDsk.arg_lens hv
  have hpd : DifferentiableOn ℂ (prj l z) (points hWin) := (Complex.differentiable_exp.comp_differentiableOn hL).add_const z
  have hpi : InjOn (prj l z) (points hWin) := fun ζ hζ ζ' hζ' he => hi hζ hζ' (add_right_cancel he)
  obtain ⟨h1, h2⟩ := conf_of half_sc hpd hpi ((Complex.continuous_im.comp_continuousOn hL.continuousOn).add hac) fun ζ hζ => by
    have hd : HasDerivAt l.liftMap (deriv l.liftMap ζ) ζ :=
      ((hL ζ hζ).differentiableAt (hWin.isOpen.mem_nhds hζ)).hasDerivAt
    have hd' : HasDerivAt (prj l z) (Complex.exp (l.liftMap ζ) * deriv l.liftMap ζ) ζ := hd.cexp.add_const z
    rw [hd'.deriv]
    exact N27_2.arg_mul (N34_5FinDsk.argOf_exp _) (ha ζ hζ)
  refine ⟨_, ?_, h2⟩
  rw [h1, points_window, ← project_image hv, image_image]; rfl

theorem atInf_eq (hv : l.valid) : EqOn (atInfinity (prj l z)) (l.chartAt z) (pt '' H) := by
  rintro _ ⟨ζ, hζ, rfl⟩
  exact (chartAt_pt hv z hζ).symm

/-- The rational pairs of windows of the plane. -/
abbrev Wp := RatIx (univ : Set ℂ)
/-- The rational pairs of windows of the half-plane. -/
abbrev Wh := RatIx (points hWin)

/-- **The curve from `x` in one disk.** -/
def Rep (k : ℝ) (l : Lens) (z x : ℂ) (u : ℕ → ℂ) (i₁ : Wh) (i₂ : Wp) (n : ℕ) (g : HField) (h : PlaneField) : Prop :=
  ∀ e : Side, RepW (pt '' points (ratW _ i₂).1)
    ((codeO (sd k) x (ang e * (sd k).σ) (ratW _ i₁).1 (ratW _ i₁).2 (restrictField (ratW _ i₁).2 g)).map (l.chartAt z))
    (codeO (sd k) (u n) (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h))

theorem restrict_pull {D V O : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} (C : Conf D V F G A) (hO : O ≤ D) (c : ℝ) (h : PlaneField) :
    restrictField O (pullAdd D F (fun v => c * A v) h) = pullAdd O F (fun v => c * A v) h := by
  rw [← N27_3Fin.pullAdd_self hO]
  have q4 := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := D) (W := O) (f := F)
    (g := fun v => v) (a := fun v => c * A v) (b := fun _ => 0) C.fd C.bij.injOn
    (fun v _ => mem_univ _) (continuousOn_const.mul C.acont) differentiableOn_id (injOn_id _)
    (fun v hv => hO hv) continuousOn_const h
  exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) h)

/-- **One disk.** -/
theorem near_chart (hk : flowing k) {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) (hv : l.valid) (hi : InjOn l.project H) {u : ℕ → ℂ}
    (hu : DenseRange u) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) {x : ℂ} (hx : x ∈ D) :
    ∃ (i₁ : Wh) (i₂ : Wp), x ∈ points (ratW _ i₁).1 ∧ points (ratW _ i₁).1 ⊆ D ∧ prj l z x ∈ points (ratW _ i₂).1 ∧
      points (ratW _ i₂).1 ⊆ prj l z '' D ∧
      ∀ᵐ g ∂gffLaw hWin m, ∀ h : PlaneField, g = l.unsigned k z h → ∃ n, u n ∈ points (ratW _ i₂).1 ∧ Rep k l z x u i₁ i₂ n g h := by
  obtain ⟨V, -, C⟩ := lens_conf hv hi z
  set F := prj l z with hF
  set G := Function.invFunOn F (points hWin) with hG
  have hw := ratW_basis (univ : Set ℂ)
  have hw' := ratW_basis (points hWin)
  have hDW : D ⊆ points hWin := hDH
  have hFD : IsOpen (F '' D) := C.homeo.isOpen hDW hD
  have hFV : F '' D ⊆ points V := by rintro _ ⟨a, ha, rfl⟩; exact C.bij.mapsTo (hDW ha)
  -- the window in the plane, and its image in the half-plane
  obtain ⟨i₂, a1, a2⟩ := hw.ex {F x} (F '' D) isCompact_singleton isConnected_singleton hFD (singleton_subset_iff.2 ⟨x, hx, rfl⟩)
    (subset_univ _)
  have a1' : F x ∈ points (ratW _ i₂).1 := singleton_subset_iff.1 a1
  let j₂ : {l // closure (points (ratW (univ : Set ℂ) l).2) ⊆ points V} := ⟨i₂, a2.trans hFV⟩
  have hB := C.pull_basis hw (subset_univ _)
  have p2 := hB.pair j₂
  have hP := hw.pair i₂
  have s12 : points (ratW _ i₂).1 ⊆ points (ratW _ i₂).2 := subset_closure.trans hP.ins.2
  have s2 : points (ratW _ i₂).2 ⊆ points V := subset_closure.trans j₂.2
  have e1 : points (pullW G (ratW _) (points V) j₂).1 = G '' points (ratW _ i₂).1 := C.homeo.symm.points_imW (s12.trans s2)
  have hxG : x ∈ points (pullW G (ratW _) (points V) j₂).1 := by
    rw [e1]; exact ⟨F x, a1', C.inv.1 (hDW hx)⟩
  obtain ⟨i₁, b1, b2⟩ := hw'.ex {x} (points (pullW G (ratW _) (points V) j₂).1 ∩ D) isCompact_singleton isConnected_singleton
    ((pullW G (ratW _) (points V) j₂).1.isOpen.inter hD) (singleton_subset_iff.2 ⟨hxG, hx⟩) (inter_subset_right.trans hDW)
  have b1' : x ∈ points (ratW _ i₁).1 := singleton_subset_iff.1 b1
  have p1 := hw'.pair i₁
  have t1 : points (ratW _ i₁).1 ⊆ points (pullW G (ratW _) (points V) j₂).1 ∩ D :=
    subset_closure.trans (p1.ins.2.trans (subset_closure.trans b2))
  have hu' : denseList (⊤ : Window) u := ⟨subset_univ _, fun v _ => hu v⟩
  obtain ⟨en, hen⟩ := exists_enum_dense hu' (V := V) le_top ⟨F x, hFV ⟨x, hx, rfl⟩⟩
  have hdq := C.pull_dense hu' le_top hen
  refine ⟨i₁, i₂, b1', t1.trans inter_subset_right, a1', s12.trans (subset_closure.trans a2), ?_⟩
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have f1 := near_half hk hm (q := fun n => G (u (en n))) p1 p2 b1' ((p1.sub.trans' (p1.ins.2.trans subset_closure) |>.trans' subset_closure).trans hdq.2)
    (t1.trans inter_subset_left)
  have f2 : ∀ᵐ g ∂gffLaw hWin m, ∀ e : Side, ∀ (U : Window) (h : Fld U), V ≤ U →
      (∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points hWin →
        restrictField O g = pullAdd O F (fun v => -chi k * arl l v) h) →
      ChartOk k (ang e * (Seed.flow k 0 0).σ) hWin V F G u en (ratW (univ : Set ℂ)) g h :=
    ae_all_iff.2 fun e => ae_chart hk (exists_version hk) C hHG hHt hHc le_rfl hm (ang e) hw (subset_univ _)
  have f3 : ∀ᵐ g ∂gffLaw hWin m, ∀ e : Side, (codeO (sd k) x (ang e * (sd k).σ) (ratW _ i₁).1 (ratW _ i₁).2
      (restrictField (ratW _ i₁).2 g)).trace ⊆ pt '' closure (points (ratW _ i₁).1) :=
    ae_all_iff.2 fun e => ae_trace hk (exists_version hk) hHG hHt hHc hm (ang e) p1 b1'
  filter_upwards [f1, f2, f3] with g ⟨n, g1, g2⟩ g3 g4 h hh
  have hq : u (en n) ∈ points (ratW _ i₂).1 := by
    have h1 := (t1 g1).1
    rw [e1] at h1
    obtain ⟨v, hv, h5⟩ := h1
    rwa [← C.gi (s2 (s12 hv)) (hen.mem n) h5]
  refine ⟨en n, hq, fun e => ?_⟩
  have H := g3 e ⊤ h le_top fun O _ hO => by
    rw [hh, uns_eq hk.1 hv hi]
    exact restrict_pull C (subset_closure.trans hO) _ h
  rw [← H.eq n j₂ hq, ← N17_2Chart.map_congr (g4 e) ((atInf_eq hv).mono (image_mono (p1.ins.2.trans (subset_closure.trans p1.sub))))]
  have hL : IsCompact (closure (points (ratW _ i₁).1) ∪ closure (points (pullW G (ratW _) (points V) j₂).2)) := p1.ins.1.union p2.cpt
  have hLD : closure (points (ratW _ i₁).1) ∪ closure (points (pullW G (ratW _) (points V) j₂).2) ⊆ points hWin :=
    union_subset (p1.ins.2.trans (subset_closure.trans p1.sub)) p2.sub
  refine RepW.map (hL.image OnePoint.continuous_coe)
    ((N43_1Fin.contOn_atInfinity hWin.isOpen C.fd.continuousOn).mono (image_mono hLD))
    ((injOn_atInfinity C.bij.injOn).mono (image_mono hLD)) ?_
    ((g4 e).trans (image_mono subset_union_left)) ((H.tr n j₂ hq).trans (image_mono subset_union_right)) (g2 e)
  rintro _ ⟨⟨a, ha, rfl⟩, -⟩
  have h1 := (t1 ha).1
  rw [e1] at h1
  obtain ⟨v, hv, rfl⟩ := h1
  exact ⟨v, hv, (congrArg pt (C.inv.2 (s2 (s12 hv)))).symm⟩

end IGBlueprint.Lib.N36_2Fin
