import IGBlueprint.Lib.N29_8PropCross
import IGBlueprint.Lib.N29_7FinLaw

/-!
# Node 29.8, proper domains: lines which agree up to a time

`Cmp a a' c T`: the lines `a` and `a' + c` agree up to the time `T`. For such lines the walls and the calibration
of a bounded lens are the walls and the calibration of the translated lens (`walls_plane`, `walls_back`,
`agrees_shL`). `field_shL`: the field of the translated lens.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Lens

/-- The passages agree up to the time `T`, up to the translation by `c`. -/
structure Cmp (a a' : Passage) (c : ℂ) (T : ℝ) : Prop where
  dom : ∀ t ≤ T, t ∈ a.I
  dom' : ∀ t ≤ T, t ∈ a'.I
  inj : InjOn a.pos a.I
  pos : ∀ t ≤ T, a'.pos t = a.pos t - c
  arg : ∀ s t, s < t → t ≤ T → a'.arg s t = a.arg s t

variable {l : Lens} {a a' d d' : Passage} {c : ℂ} {T : ℝ}

/-- The translated passage. -/
def up (a : Passage) (c : ℂ) : Passage := ⟨a.I, fun t => a.pos t + c, a.arg, a.offset⟩

theorem Cmp.packed (h : Cmp a a' c T) : a.packedTo T = (up a' c).packedTo T :=
  packedTo_congr fun t ht => by show _ = a'.pos t + c; rw [h.pos t ht, sub_add_cancel]

theorem walls_plane (hv : l.valid) (hK : IsCompact (closure (points l.dom))) (ha : ProperLine a'.pos)
    (hd : ProperLine d'.pos) (h : Cmp a a' c T) (h' : Cmp d d' c T)
    (hw : l.walls (a.packedTo T) (d.packedTo T)) :
    (shL l c).walls (a'.packedTo T) (d'.packedTo T) := by
  rw [h.packed, h'.packed] at hw
  exact walls_shL hv hK (properLine_add ha c) ha (fun t _ => (add_sub_cancel_right _ _).symm)
    (properLine_add hd c) hd (fun t _ => (add_sub_cancel_right _ _).symm) hw

theorem walls_back (hv : l.valid) (hK : IsCompact (closure (points l.dom))) (ha : ProperLine a'.pos)
    (hd : ProperLine d'.pos) (h : Cmp a a' c T) (h' : Cmp d d' c T)
    (hw : l.walls (a'.packedTo T) (d'.packedTo T)) :
    (shL l (-c)).walls (a.packedTo T) (d.packedTo T) := by
  rw [h.packed, h'.packed]
  exact walls_shL hv hK ha (properLine_add ha c) (fun t _ => (sub_neg_eq_add _ _).symm)
    hd (properLine_add hd c) (fun t _ => (sub_neg_eq_add _ _).symm) hw

/-- The points of a wall are drawn before the time `T`. -/
theorem wall_time (hv : l.valid) (ha : ProperLine a.pos) {s : Side}
    (hp : (a.packedTo T).precedes l.entry l.exit)
    (hb : ((a.packedTo T).between l.entry l.exit).openTrace = bank l.chart s) :
    ∀ x ∈ s.ray, ∃ u ≤ T, l.liftMap ((x : ℝ) : ℂ) = a.pos u := by
  intro x hx
  obtain ⟨s₀, s₁, h0, h01, h1, hT, -, -, hbt⟩ := stopped_walls ha (entry_ne_exit hv) hp
  obtain ⟨w, -, hw, t, ht, he⟩ := lift_wall h0 h1.2.le (hb.symm.trans hbt) hx
  obtain ⟨u, hu, hue⟩ := early_point h1 hT (h0.trans ht.1.le) ht.2.le he.symm
  exact ⟨u, hu, by rw [hw, hue]⟩

/-- **The calibration on another sheet.** -/
theorem agrees_shL {s : Side} (hx : ∀ x ∈ s.ray, ∃ u ≤ T, l.liftMap ((x : ℝ) : ℂ) = a.pos u)
    (hI : ∀ t ≤ T, t ∈ a.I) (hI' : ∀ t ≤ T, t ∈ a'.I) (hj : InjOn a'.pos a'.I)
    (hpos : ∀ t ≤ T, a'.pos t = a.pos t - c)
    (harg : ∀ s t, s < t → t ≤ T → a'.arg s t = a.arg s t) (h : l.agrees a s) :
    (shL l c).agrees a' s := by
  have key : ∀ x ∈ s.ray, ∀ u ∈ a'.I, (shL l c).liftMap ((x : ℝ) : ℂ) = a'.pos u →
      u ≤ T ∧ l.liftMap ((x : ℝ) : ℂ) = a.pos u := fun x hxs u hu he => by
    obtain ⟨v, hv, hve⟩ := hx x hxs
    rw [liftMap_shL, hve, ← hpos v hv] at he
    rw [← hj (hI' v hv) hu he]; exact ⟨hv, hve⟩
  intro u hu v hv huv x hxs y hys h1 h2
  obtain ⟨-, h1'⟩ := key x hxs u hu h1
  obtain ⟨hvT, h2'⟩ := key y hys v hv h2
  rw [harg u v huv hvT]
  exact h u (hI u (huv.le.trans hvT)) v (hI v hvT) huv x hxs y hys h1' h2'

theorem walls_dil {r : ℝ} (hr : 0 < r) {X Y : Curve} (h : l.walls X Y) : (dil l r).walls X Y := by
  have he : (dil l r).entry = l.entry := by
    show (dil l r).chart (pt 0) = l.chart (pt 0)
    rw [dil_pt, mul_zero]
  have hx : (dil l r).exit = l.exit := rfl
  have hb : ∀ s : Side, bank (dil l r).chart s = bank l.chart s := fun s => by
    unfold bank
    show (l.chart ∘ dilation r) '' s.physicalRay = _
    rw [image_comp, PocketExist.image_dil_ray hr]
  unfold Lens.walls
  rw [he, hx, hb, hb]; exact h

/-- The scale of the chart of the chosen size. -/
theorem exists_scale (hL : LiftOK l) : ∃ r : ℝ, 0 < r ∧ (dil l r).scaled := by
  have hd : DenseRange planeList := Classical.epsilon_spec (TopologicalSpace.exists_dense_seq ℂ)
  have hne : {i | planeList i ∈ l.physical}.Nonempty := by
    obtain ⟨i, hi⟩ := hd.exists_mem_open (physical_open l)
      ⟨_, mem_image_of_mem _ (hL.maps (show I ∈ H by show 0 < I.im; simp))⟩
    exact ⟨i, hi⟩
  obtain ⟨w, hw, hwe⟩ := Nat.sInf_mem hne
  obtain ⟨z, hz, rfl⟩ := hL.surj hw
  have hz0 : z ≠ 0 := fun h => by
    have : 0 < z.im := hz
    rw [h] at this; simp at this
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine ⟨‖z‖, hr, (‖z‖⁻¹ : ℝ) * z, ?_, ?_, ?_⟩
  · show 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
    have : 0 < z.im := hz
    rw [Complex.im_ofReal_mul]; positivity
  · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  · show cexp ((dil l ‖z‖).liftMap _) = _
    rw [liftMap_dil, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hr.ne', ofReal_one, one_mul]
    exact hwe

/-! ### Fields -/

theorem restrict_apply {U V : Window} (hVU : V ≤ U) (h : Fld U) {φ : Test U} {ψ : Test V}
    (hφ : ∀ z, φ z = ψ z) : restrictField V h ψ = h φ := by
  rw [N4_7.restrictField_apply hVU]
  congr 1
  ext z
  rw [N4_7.asTest_apply hVU, hφ]

theorem exp_turns (M : ℤ) : cexp ((fullTurn : ℂ) * M * I) = 1 := by
  rw [show ((fullTurn : ℂ) * M * I) = M * (2 * π * I) by unfold fullTurn; push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I M

/-- **The field of the translated lens.** -/
theorem field_shL {U W : Window} (hWU : W ≤ U) (hlW : l.physical ⊆ points W) {p : Seed} {φ : ℝ}
    (hd : DifferentiableOn ℂ l.project H) (hi : InjOn l.project H) (hm : MapsTo l.project H l.physical)
    {h : Fld U} {g : PlaneField} {M : ℤ}
    (hcc : ContinuousOn (corr p (shL l (fullTurn * M * I)) φ) H)
    (hfg : restrictField W h = restrictField W (shift g (M * p.r))) :
    l.field p φ h = (shL l (fullTurn * M * I)).field p φ g := by
  set c : ℂ := fullTurn * M * I with hcdef
  have hc : cexp c = 1 := exp_turns M
  have hcorr : ∀ z, corr p l φ z = corr p (shL l c) φ z - M * p.r := fun z => by
    have h1 : (shL l c).argument z = l.argument z := rfl
    have h2 : c.re = 0 := by simp [hcdef]
    have h3 : c.im = fullTurn * M := by simp [hcdef]
    have h4 : (p.A + p.σ) * fullTurn = p.r := by
      have : (fullTurn : ℝ) ≠ 0 := by unfold fullTurn; positivity
      unfold Seed.A; field_simp; ring
    unfold corr
    rw [liftMap_shL, Complex.sub_im, Complex.sub_re, h1, h2, h3, ← h4]; ring
  have hcl : ContinuousOn (corr p l φ) H :=
    (hcc.sub continuousOn_const).congr fun z _ => hcorr z
  have hmW : MapsTo l.project (points hWin) (points W) := fun z hz => hlW (hm hz)
  have hmU : MapsTo l.project (points hWin) (points U) := fun z hz => hWU (hmW hz)
  have hmT : MapsTo l.project (points hWin) (points (⊤ : Window)) := fun _ _ => by
    rw [N29_1.points_top]; trivial
  obtain ⟨P, hP, -, hP2⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := hWin) hd hi hmU
  obtain ⟨Q, hQ, -, -⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := hWin) hd hi hmW
  obtain ⟨R, hR, hR1, hR2⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := hWin) hd hi hmT
  refine N25_2Pin.fld_ext fun ψ => ?_
  show pullAdd hWin l.project (corr p l φ) h ψ = pullAdd hWin (shL l c).project (corr p (shL l c) φ) g ψ
  rw [project_shL l hc, hP2 _ hcl, hR2 _ hcc]
  have e1 : h (P ψ) = g (R ψ) + M * p.r * mass ψ := by
    rw [← restrict_apply hWU h (ψ := Q ψ) fun z => by rw [hP, hQ], hfg,
      restrict_apply le_top (shift g (M * p.r)) (φ := R ψ) fun z => by rw [hR, hQ],
      N25_2Pin.shift_apply, hR1]
  have e2 : ∫ z, corr p l φ z * ψ z = (∫ z, corr p (shL l c) φ z * ψ z) - M * p.r * mass ψ := by
    have : (fun z => corr p l φ z * ψ z) = fun z => corr p (shL l c) φ z * ψ z - M * p.r * ψ z := by
      funext z; rw [hcorr]; ring
    rw [this, integral_sub (N4_6FieldCompose.integrable_mul_test hcc ψ)
      (N4_6FieldCompose.integrable_mul_test continuousOn_const ψ), integral_const_mul, mass]
  rw [e1, e2]; ring

end IGBlueprint.Lib.N29_8Prop
