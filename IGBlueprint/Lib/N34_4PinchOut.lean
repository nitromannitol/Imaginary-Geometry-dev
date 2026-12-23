import IGBlueprint.Lib.N34_4LineExit
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N24_5RayCore

/-!
# 34.4: after the pinch at the exit the line does not turn back into the open room

`pinch_out` is the statement of the sub-root `RoomMergeRoot`, with one added hypothesis `hpe`: the
statement of the open piece `pinch_is_end` (a common point of the walls in the closed room is its
entry or its exit). The line stays between the two walls (`line_stays`), so a visit to the open
room just after the exit, followed back in time, can leave the closed room only through a point of
both walls (`path_pinch`); there is none, so `LastIn` is contradicted.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)
open IGBlueprint.Lib.N34_3 (packed_injective continuous_packed)
open IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N24_5Ray

local notation "I" => unitInterval

variable {Ω : Type} [MeasurableSpace Ω]

/-- The initial stretch of `c` in the closed room, with its lift `l`, ends at `s`: no lift stays
longer. Stated on the lift, since two sheets of the closed room can have the same image. -/
def LastIn (z : ℂ) (c : Curve) (m : Lens) (s : ℝ) (l : ℝ → ℂ) : Prop :=
  ∀ s' > s, s' ≤ 1 → ∀ l' : ℝ → ℂ, ContinuousOn l' (Icc 0 s') → EqOn l' l (Icc 0 s) →
    ¬ ∀ r ∈ Icc 0 s', l' r ∈ closure (points m.dom) ∧ c.run r = pt (z + Complex.exp (l' r))

/-- Two continuous logarithms of one function on an interval which agree at a point agree. -/
private theorem lift_eqOn {f g : ℝ → ℂ} {S : Set ℝ} (hS : IsPreconnected S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (he : ∀ r ∈ S, Complex.exp (f r) = Complex.exp (g r)) {a : ℝ} (ha : a ∈ S) (h0 : f a = g a) :
    EqOn f g S := by
  have hp : (0:ℝ) < 2 * π := Real.two_pi_pos
  set d : ℝ → ℝ := fun r => (f r - g r).im / (2 * π) with hd
  have hdc : ContinuousOn d S := (Complex.continuous_im.comp_continuousOn (hf.sub hg)).div_const _
  have hint : ∀ r ∈ S, ∃ n : ℤ, f r - g r = n * (2 * π * Complex.I) ∧ d r = n := by
    intro r hr
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he r hr)
    have h1 : f r - g r = n * (2 * π * Complex.I) := by rw [hn]; ring
    refine ⟨n, h1, ?_⟩
    simp only [hd, h1]
    have : ((n:ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by
      simp [Complex.mul_im]
    rw [this, mul_div_assoc, div_self hp.ne', mul_one]
  intro r hr
  obtain ⟨n, hn, hdn⟩ := hint r hr
  have hda : d a = 0 := by simp [hd, h0]
  have hn0 : n = 0 := by
    by_contra hne
    have himg : (d '' S).OrdConnected := (hS.image d hdc).ordConnected
    have h1 : d a ∈ d '' S := ⟨a, ha, rfl⟩
    have h2 : d r ∈ d '' S := ⟨r, hr, rfl⟩
    have hhalf : ∃ y ∈ d '' S, ∀ m : ℤ, y ≠ m := by
      have key : ∀ m : ℤ, (1/2 : ℝ) ≠ m ∧ (-(1/2) : ℝ) ≠ m := by
        intro m
        constructor <;> intro h
        · have h3 : ((2*m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_injective h3
          omega
        · have h3 : ((2*m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_injective h3
          omega
      rcases lt_or_gt_of_ne hne with h | h
      · have h4 : (n:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        refine ⟨-(1/2), himg.out h2 h1 ⟨?_, ?_⟩, fun m => (key m).2⟩
        · rw [hdn]; linarith
        · rw [hda]; norm_num
      · have h4 : (1:ℝ) ≤ n := by exact_mod_cast Int.add_one_le_of_lt h
        refine ⟨1/2, himg.out h1 h2 ⟨?_, ?_⟩, fun m => (key m).1⟩
        · rw [hda]; norm_num
        · rw [hdn]; linarith
    obtain ⟨y, ⟨q, hq, rfl⟩, hy⟩ := hhalf
    obtain ⟨m, -, hm⟩ := hint q hq
    exact hy m hm
  rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn
  exact hn

/-- **The deterministic step.** `A` is a line between two walls which passes at time `u` through a
pinch `q` of the room and visits the open room at times after `u` arbitrarily close to it; then it
stays in the closed room for a while after `u`. -/
private theorem stays_after {f₁ f₂ : ℝ → ℂ} (h1 : ProperLine f₁) (h2 : ProperLine f₂) {u0 : ℂ}
    {β : ℝ → ℂ} (hβ : Continuous β)
    (hC : ∀ v, β v ∈ closure (upSet f₁) ∩ closure (downSet f₂)) {u δ : ℝ}
    (hno : ∀ t ∈ Ioc u (u + δ),
      β t ∈ closure (connectedComponentIn (upSet f₁ ∩ downSet f₂) u0) →
      β t ∈ range f₁ → β t ∈ range f₂ → False)
    {t : ℝ} (ht : t ∈ Ioc u (u + δ)) (htD : β t ∈ connectedComponentIn (upSet f₁ ∩ downSet f₂) u0) :
    ∀ v ∈ Ioc u t, β v ∈ closure (connectedComponentIn (upSet f₁ ∩ downSet f₂) u0) := by
  intro v hv
  by_contra hcon
  obtain ⟨s, hs, hsD, hs1, hs2⟩ := path_pinch h1 h2 (u0 := u0) (ℓ := fun r => β (t - r))
    (t := t - v) (sub_nonneg.2 hv.2) (hβ.comp (continuous_const.sub continuous_id)).continuousOn
    (by simpa using htD) (fun r _ => hC (t - r)) (by simpa using hcon)
  refine hno (t - s) ⟨?_, ?_⟩ (hsD s ⟨hs.1, le_rfl⟩) hs1 hs2
  · have := hs.2; linarith [hv.1]
  · linarith [hs.1, ht.2]

/-- **After the pinch at the exit the line does not turn back into the open room.** -/
theorem pinch_out (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3)
    (hT : ∀ θ φ : ℝ, (θ = π/2 ∨ θ = -π/2) → (φ = π/2 ∨ φ = -π/2) → TwoSeedRule k θ φ)
    (hk : 8/3 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e)
    (θ : ℝ) (hθ : θ = π/2 ∨ θ = -π/2) (w : ℂ) (hwz : w ≠ z) (Lθ : Ω → Ray)
    (hLθ : ordinarySample P (.plane (period k)) k w θ h Lθ)
    (hpe : ∀ (m : Lens) (a b : Passage), a.line → b.line → m.incident a b →
      N29_1.Above a.pos b.pos → ∀ q ∈ closure (points m.dom), q ∈ range a.pos →
      q ∈ range b.pos → packed q = m.entry ∨ packed q = m.exit) :
    ∀ᵐ x ∂P, ∀ (e : Side) (m : Lens), m.atWalls k (wallData L R x) e →
      w ∈ points (m.window z) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ l : ℝ → ℂ, ContinuousOn l (Icc 0 s) →
      (∀ r ∈ Icc 0 s, l r ∈ closure (points m.dom) ∧
        (planeBranch w (Lθ x)).run r = pt (z + Complex.exp (l r))) →
      l s ∈ range (incidentPair k (wallData L R x) e).1.pos →
      l s ∈ range (incidentPair k (wallData L R x) e).2.pos →
      LastIn z (planeBranch w (Lθ x)) m s l → packed (l s) = m.exit →
      ∀ g : ℝ → Sph, ContinuousOn g I →
      (∀ u, g (sig u) = pt ((Passage.ray ⊤ w (Lθ x) k θ).pos u)) →
      ∀ φ : I ≃o I, (∀ t : I, (planeBranch w (Lθ x)).run t = g (φ t)) →
      ∀ hs : s ∈ Icc (0:ℝ) 1, ∀ u : ℝ, sig u = φ ⟨s, hs⟩ →
      ∀ A : Passage, Tame A →
        (∀ t, Complex.exp (A.pos t) + z = (Passage.ray ⊤ w (Lθ x) k θ).pos t) → A.pos u = l s →
        ∃ δ > 0, ∀ t ∈ Ioc u (u + δ), A.pos t ∉ points m.dom := by
  have hk0 : 0 < k := by linarith
  have hk' : flowing k := ⟨hk0, hu⟩
  have hzw : z ≠ w := Ne.symm hwz
  obtain ⟨hflow, -, -⟩ := band_parameters k hk0 hu
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hflow
  have hfits : (Background.plane (period k)).fits (.flow k 0 0) := hl.1
  have hU : (Background.plane (period k)).U = ⊤ := rfl
  have hpol := N28_4.polarity (Seed.flow k 0 0) hgood hk'.2 (sub_ne_zero.2 hzw)
  have hany : ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, True := Eventually.of_forall fun _ => trivial
  have hθ' : (π/2 : ℝ) = π/2 ∨ (π/2 : ℝ) = -π/2 := Or.inl rfl
  have hθ'' : (-π/2 : ℝ) = π/2 ∨ (-π/2 : ℝ) = -π/2 := Or.inr rfl
  filter_upwards [cellLines k P z h L R h28_3 hk0 hu hp hl hr,
    N28_4.ae_ray_rep hk' hU hLθ.2.2 hpol, N28_4.ae_ray_rep hk' hU hl.2.2 hany,
    N28_4.ae_ray_rep hk' hU hr.2.2 hany,
    hT (π/2) θ hθ' hθ (.plane (period k)) P h hfits hU hp hl.2.1 z w L Lθ hzw hl.2.2 hLθ.2.2,
    hT (-π/2) θ hθ'' hθ (.plane (period k)) P h hfits hU hp hl.2.1 z w R Lθ hzw hr.2.2 hLθ.2.2]
    with x hcell hrep hrepL hrepR hruleL hruleR
  intro e m hm hw s hs l hlc hlr h1 h2 hlast hexit g _ hg2 φ hφ hs' u hsu A hA hexp hAu
  obtain ⟨γ, -, hgen, hcob, hLog, hcont, ⟨i, hi⟩, -⟩ := hrep
  obtain ⟨γL, -, hgenL, hcobL, hLogL, hcontL, ⟨iL, hiL⟩, -⟩ := hrepL
  obtain ⟨γR, -, hgenR, hcobR, hLogR, hcontR, ⟨iR, hiR⟩, -⟩ := hrepR
  -- the two walls
  set b := incidentPair k (wallData L R x) e with hb
  have hcell' : b.1.line ∧ b.2.line ∧ N29_1.Above b.1.pos b.2.pos ∧
      N29_1.Above b.2.pos (N29_5.deckLine b.1 1) := hcell e
  have hP1 : ProperLine b.1.pos := N29_5.properLine_of_line hcell'.1
  have hP2 : ProperLine b.2.pos := N29_5.properLine_of_line hcell'.2.1
  obtain ⟨hgapo, hgapi⟩ := gap_facts k (wallData L R x) e (hcell e)
  have hgap : b.1.gapRegion b.2 = upSet b.1.pos ∩ downSet b.2.pos := rfl
  have hinc : m.incident b.1 b.2 := hm.1
  obtain ⟨-, ⟨u0, -, hdom⟩, -⟩ := hm.1
  have hDsub : points m.dom ⊆ b.1.gapRegion b.2 := by
    rw [hdom]
    exact connectedComponentIn_subset _ _
  have hDeq : points m.dom = connectedComponentIn (upSet b.1.pos ∩ downSet b.2.pos) u0 := by
    rw [hdom, hgap]
  have hDo : IsOpen (points m.dom) := m.dom.2
  -- the start of the lift of `w`
  have himg : IsOpen ((fun x => x + z) '' m.physical) := by
    refine (Homeomorph.addRight z).isOpenMap _ ?_
    unfold Lens.physical
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨d, hd, rfl⟩
    have h3 := (Complex.hasStrictDerivAt_exp d).map_nhds_eq (Complex.exp_ne_zero d)
    rw [← h3]
    exact image_mem_map (hDo.mem_nhds hd)
  have hwin : points (m.window z) = (fun x => x + z) '' (Complex.exp '' points m.dom) :=
    himg.interior_eq
  rw [hwin] at hw
  obtain ⟨_, ⟨l0, hl0D, rfl⟩, hl0e⟩ := hw
  -- the line from `w`
  set bw : Passage := Passage.ray ⊤ w (Lθ x) k θ with hbw
  obtain ⟨-, -, hbwlim⟩ := N28_4.ray_passage hgen hcob hLog hcont hi w k θ
  -- the run at the passage time `v`
  set φr : ℝ → ℝ := fun r => (φ (projIcc 0 1 zero_le_one r) : ℝ) with hφr
  have hφc : Continuous φr :=
    continuous_subtype_val.comp (φ.continuous.comp continuous_projIcc)
  have hφv : ∀ r (hr : r ∈ Icc (0:ℝ) 1), φr r = φ ⟨r, hr⟩ := fun r hr => by
    simp only [hφr, projIcc_of_mem zero_le_one hr]
  have hφ0 : φ ⟨0, by simp⟩ = ⟨0, by simp⟩ := by
    have h3 : (⟨0, by simp⟩ : I) = ⊥ := rfl
    rw [h3]; exact φ.map_bot
  have hφ1 : φ ⟨1, by simp⟩ = ⟨1, by simp⟩ := by
    have h3 : (⟨1, by simp⟩ : I) = ⊤ := rfl
    rw [h3]; exact φ.map_top
  set τ : ℝ → ℝ := fun v => ((φ.symm ⟨sig v, sig_mem v⟩ : I) : ℝ) with hτ
  have hτI : ∀ v, τ v ∈ Icc (0:ℝ) 1 := fun v => (φ.symm ⟨sig v, sig_mem v⟩).2
  have hτc : Continuous τ := by
    have h3 : Continuous (fun v => (⟨sig v, sig_mem v⟩ : I)) := by
      refine Continuous.subtype_mk ?_ _
      unfold sig
      exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
        fun v => by positivity
    exact continuous_subtype_val.comp (φ.symm.continuous.comp h3)
  have hτm : StrictMono τ := by
    intro a c hac
    exact φ.symm.strictMono (show (⟨sig a, sig_mem a⟩ : I) < ⟨sig c, sig_mem c⟩ from
      sig_strictMono hac)
  have hτu : τ u = s := by
    have h3 : (⟨sig u, sig_mem u⟩ : I) = φ ⟨s, hs'⟩ := Subtype.ext hsu
    simp only [hτ, h3, OrderIso.symm_apply_apply]
  have hrunτ : ∀ v, (planeBranch w (Lθ x)).run (τ v) = pt (z + Complex.exp (A.pos v)) := by
    intro v
    have h3 := hφ (φ.symm ⟨sig v, sig_mem v⟩)
    rw [OrderIso.apply_symm_apply] at h3
    rw [show τ v = ((φ.symm ⟨sig v, sig_mem v⟩ : I) : ℝ) from rfl, h3]
    show g (sig v) = _
    rw [hg2, add_comm, hexp]
  -- the lift of the past is the line
  have hAexp : ∀ v ≤ u, Complex.exp (A.pos v) = Complex.exp (l (τ v)) := by
    intro v hv
    have hmem : τ v ∈ Icc 0 s := ⟨(hτI v).1, hτu ▸ hτm.monotone hv⟩
    have h3 := (hlr _ hmem).2.symm.trans (hrunτ v)
    exact (add_left_cancel (OnePoint.coe_injective h3)).symm
  have hτmem : MapsTo τ (Iic u) (Icc 0 s) := fun v hv =>
    ⟨(hτI v).1, hτu ▸ hτm.monotone hv⟩
  have hpast : EqOn A.pos (l ∘ τ) (Iic u) :=
    lift_eqOn isPreconnected_Iic hA.cont.continuousOn (hlc.comp hτc.continuousOn hτmem) hAexp
      (self_mem_Iic) (by rw [Function.comp, hτu]; exact hAu)
  -- the start
  have hτbot : Tendsto τ atBot (𝓝 0) := by
    have h3 : Tendsto (fun v => (⟨sig v, sig_mem v⟩ : I)) atBot (𝓝 ⟨0, by simp⟩) := by
      refine tendsto_subtype_rng.2 ?_
      show Tendsto sig atBot (𝓝 0)
      have h4 : Tendsto (fun v => Real.exp v / (1 + Real.exp v)) atBot (𝓝 (0 / (1 + 0))) :=
        Real.tendsto_exp_atBot.div (tendsto_const_nhds.add Real.tendsto_exp_atBot) (by norm_num)
      rw [zero_div] at h4
      exact h4
    have h5 : φ.symm ⟨0, by simp⟩ = ⟨0, by simp⟩ := by
      exact (OrderIso.symm_apply_eq φ).2 hφ0.symm
    have h6 := (continuous_subtype_val.comp φ.symm.continuous).tendsto (⟨0, by simp⟩ : I)
    rw [Function.comp, h5] at h6
    exact h6.comp h3
  have h0s : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.1⟩
  have hAbot : Tendsto A.pos atBot (𝓝 (l 0)) := by
    have h3 : Tendsto (l ∘ τ) atBot (𝓝 (l 0)) := by
      refine (hlc 0 h0s).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hτbot, ?_⟩)
      filter_upwards [eventually_le_atBot u] with v hv
      exact hτmem hv
    refine h3.congr' ?_
    filter_upwards [eventually_le_atBot u] with v hv
    exact (hpast hv).symm
  have hl00 : l 0 = l0 := by
    have h3 : Complex.exp (l 0) + z = w := by
      refine tendsto_nhds_unique ?_ hbwlim
      refine (((Complex.continuous_exp.tendsto _).comp hAbot).add_const z).congr fun v => ?_
      exact hexp v
    have h4 : Complex.exp (l 0) = Complex.exp l0 := add_right_cancel (h3.trans hl0e.symm)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    -- points of the open room near `l 0` and their translates near `l0`
    have h5 : ∀ᶠ y in 𝓝 (l 0), y - n * (2 * π * Complex.I) ∈ points m.dom := by
      refine (continuous_id.sub continuous_const).tendsto (l 0) |>.eventually_mem
        (hDo.mem_nhds ?_)
      simpa [hn] using hl0D
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 (hlr 0 h0s).1 _ h5
    have h6 : y = y - n * (2 * π * Complex.I) := by
      refine hgapi (hDsub hy2) (hDsub hy1) ?_
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by ring⟩
    rw [hn]
    linear_combination h6
  have hβ0 : ∀ᶠ v in atBot, A.pos v ∈ upSet b.1.pos ∩ downSet b.2.pos :=
    hAbot.eventually_mem ((hgap ▸ hgapo).mem_nhds (hl00 ▸ hDsub hl0D))
  -- the line stays between the walls
  have hstay : ∀ (ψ : ℝ), (ψ = π/2 ∨ ψ = -π/2) → ∀ (Y : Ray) (f : ℝ → ℂ), ProperLine f →
      (∀ u, Complex.exp (f u) + z = (Passage.ray ⊤ z Y k ψ).pos u) →
      MeetRuleAt k (Passage.ray ⊤ z Y k ψ) bw → ∀ {S S' : Set ℂ}, SidePair f S S' →
      (∀ᶠ v in atBot, A.pos v ∈ S) → ∀ v, A.pos v ∈ closure S := by
    intro ψ hψ Y f hf hpos hrule S S' hS h0
    refine line_stays hf hA.cont (Passage.ray ⊤ z Y k ψ) bw z (funext fun u => (hpos u).symm)
      (funext fun u => (hexp u).symm) hk' hrule ?_ hS h0
    exact offset_sub_ray (⊤ : Window) z w Y (Lθ x) k ψ θ hψ hθ
  have hβC : ∀ v, A.pos v ∈ closure (upSet b.1.pos) ∩ closure (downSet b.2.pos) := by
    have hpair : (∀ (u : ℝ), Complex.exp (b.1.pos u) + z
          = (Passage.ray ⊤ z (e.select (L x) (R x)) k (e.select (π/2) (-π/2))).pos u) ∧
        (∀ (u : ℝ), Complex.exp (b.2.pos u) + z
          = (Passage.ray ⊤ z (e.select (R x) (L x)) k (e.select (-π/2) (π/2))).pos u) := by
      have hposW : ∀ (γW : PlaneRay) (iW : ℤ) (Y : Ray) (ψ : ℝ), γW.generated →
          Tendsto γW.η atTop (Bornology.cobounded ℂ) → N29_1.LogProps γW →
          Continuous γW.tipLog →
          Y = (γW.addIndex iW).sequence → ∀ (j i' : ℤ) (u : ℝ),
          Complex.exp (deck j (Ray.logPath ⊤ (Y.addIndex i') u)) + z
            = (Passage.ray ⊤ z Y k ψ).pos u := by
        intro γW iW Y ψ hgW hcW hLW hcoW hY j i' u
        rw [(N28_4.ray_passage hgW hcW hLW hcoW hY z k ψ).1]
        have hdeck : ∀ (j : ℤ) (y : ℂ), Complex.exp (deck j y) = Complex.exp y := fun j y =>
          Complex.exp_eq_exp_iff_exists_int.2 ⟨j, by unfold deck fullTurn; push_cast; ring⟩
        rw [hdeck, N27_1.TurnShift.logPath_addIndex, hdeck, hY,
          N29_1.logPath_sequence hLW.toTipProps iW u, hdeck,
          N29_1.exp_tipLog (hLW.tip u) (hLW.ne u)]
      have hL' := hposW γL iL (L x) (π/2) hgenL hcobL hLogL hcontL hiL
      have hR' := hposW γR iR (R x) (-π/2) hgenR hcobR hLogR hcontR hiR
      rw [hb]
      cases e
      · exact ⟨fun u => hL' _ _ u, fun u => hR' _ _ u⟩
      · exact ⟨fun u => hR' _ _ u, fun u => hL' _ _ u⟩
    intro v
    obtain ⟨hp1, hp2⟩ := hpair
    have hrule : ∀ (e' : Side),
        MeetRuleAt k (Passage.ray ⊤ z (e'.select (L x) (R x)) k (e'.select (π/2) (-π/2))) bw := by
      intro e'
      cases e'
      · exact hruleL.2.2
      · exact hruleR.2.2
    have hrule' : ∀ (e' : Side),
        MeetRuleAt k (Passage.ray ⊤ z (e'.select (R x) (L x)) k (e'.select (-π/2) (π/2))) bw := by
      intro e'
      cases e'
      · exact hruleR.2.2
      · exact hruleL.2.2
    have hψ1 : ∀ e' : Side, e'.select (π/2) (-π/2) = π/2 ∨ e'.select (π/2) (-π/2) = -π/2 := by
      intro e'; cases e'
      exacts [Or.inl rfl, Or.inr rfl]
    have hψ2 : ∀ e' : Side, e'.select (-π/2) (π/2) = π/2 ∨ e'.select (-π/2) (π/2) = -π/2 := by
      intro e'; cases e'
      exacts [Or.inr rfl, Or.inl rfl]
    refine ⟨?_, ?_⟩
    · exact hstay _ (hψ1 e) _ _ hP1 hp1 (hrule e) (S := upSet b.1.pos) (S' := downSet b.1.pos)
        (Or.inl ⟨rfl, rfl⟩) (hβ0.mono fun _ h => h.1) v
    · exact hstay _ (hψ2 e) _ _ hP2 hp2 (hrule' e) (S := downSet b.2.pos) (S' := upSet b.2.pos)
        (Or.inr ⟨rfl, rfl⟩) (hβ0.mono fun _ h => h.2) v
  -- near the passage time the line meets neither the entry nor the exit again
  have hex : ∀ᶠ t in 𝓝[>] u, A.pos t ≠ l s ∧ (m.entry ≠ m.exit → packed (A.pos t) ≠ m.entry) := by
    have h3 : ∀ᶠ t in 𝓝[>] u, A.pos t ≠ l s := by
      obtain ⟨d, hd, -, -, hinj, -⟩ := hA.arcs u
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right u hd)] with t ht h
      have h4 := hinj ⟨by linarith [ht.1], ht.2.le⟩ ⟨by linarith, by linarith⟩ (h.trans hAu.symm)
      exact ht.1.ne' h4
    refine h3.and ?_
    by_cases hee : m.entry = m.exit
    · exact Eventually.of_forall fun _ h => absurd hee h
    have h4 : Tendsto (fun t => packed (A.pos t)) (𝓝[>] u) (𝓝 m.exit) := by
      have h5 := ((continuous_packed.comp hA.cont).tendsto u).mono_left
        (nhdsWithin_le_nhds (s := Ioi u))
      rwa [Function.comp, hAu, hexit] at h5
    filter_upwards [h4.eventually_ne (Ne.symm hee)] with t ht _
    exact ht
  obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hex
  have huc : u < c := hc
  refine ⟨c - u, sub_pos.2 huc, fun t ht htD => ?_⟩
  have hδ : u + (c - u) = c := by ring
  have hstays := stays_after hP1 hP2 (u0 := u0) hA.cont hβC (u := u) (δ := c - u)
    (fun t' ht' hcl h1' h2' => by
      rw [hδ] at ht'
      obtain ⟨hne, hent⟩ := hsub ht'
      rcases hpe m b.1 b.2 hcell'.1 hcell'.2.1 hinc hcell'.2.2.1 (A.pos t') (hDeq ▸ hcl) h1' h2'
        with h5 | h5
      · by_cases hee : m.entry = m.exit
        · exact hne (packed_injective (h5.trans (hee.trans hexit.symm)))
        · exact hent hee h5
      · exact hne (packed_injective (h5.trans hexit.symm)))
    ht (hDeq ▸ htD)
  -- so the lift goes on in the closed room, against `LastIn`
  set s' := τ t with hs'def
  have hss' : s < s' := hτu ▸ hτm ht.1
  set l' : ℝ → ℂ := fun r => if r ≤ s then l r
    else A.pos (Real.log (φr r / (1 - φr r))) with hl'
  have hinv : ∀ v, Real.log (φr (τ v) / (1 - φr (τ v))) = v := by
    intro v
    have h3 : φr (τ v) = sig v := by
      rw [hφv _ (hτI v)]
      have h4 : (⟨τ v, hτI v⟩ : I) = φ.symm ⟨sig v, sig_mem v⟩ := rfl
      rw [h4, OrderIso.apply_symm_apply]
    rw [h3]
    have h5 : sig v / (1 - sig v) = Real.exp v := by
      unfold sig
      have : (1 + Real.exp v) ≠ 0 := by positivity
      field_simp
      ring
    rw [h5, Real.log_exp]
  have hsurj : ∀ r ∈ Icc s s', ∃ v ∈ Icc u t, τ v = r := by
    intro r hr
    have h3 := intermediate_value_Icc ht.1.le hτc.continuousOn
    rw [hτu] at h3
    exact h3 hr
  have hafter : ∀ r ∈ Icc s s', l' r = A.pos (Real.log (φr r / (1 - φr r))) := by
    intro r hr
    by_cases hrs : r ≤ s
    · have h3 : r = s := le_antisymm hrs hr.1
      simp only [hl', ite_eq_left hrs]
      rw [h3, ← hτu, hinv, hτu, hAu]
    · simp only [hl', ite_eq_right hrs]
  have hl'c : ContinuousOn l' (Icc 0 s') := by
    have h3 : Icc 0 s' = Icc 0 s ∪ Icc s s' := (Icc_union_Icc_eq_Icc hs.1 hss'.le).symm
    rw [h3]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hlc.congr fun r hr => by simp only [hl', ite_eq_left hr.2]
    · refine ContinuousOn.congr ?_ hafter
      have hlt : ∀ r ∈ Icc s s', 0 < φr r ∧ φr r < 1 := by
        intro r hr
        obtain ⟨v, -, hv⟩ := hsurj r hr
        have h4 : φr r = sig v := by
          rw [← hv, hφv _ (hτI v)]
          have h5 : (⟨τ v, hτI v⟩ : I) = φ.symm ⟨sig v, sig_mem v⟩ := rfl
          rw [h5, OrderIso.apply_symm_apply]
        rw [h4]
        exact ⟨sig_pos v, sig_lt_one v⟩
      refine hA.cont.comp_continuousOn (ContinuousOn.log ?_ fun r hr => ?_)
      · exact hφc.continuousOn.div (continuousOn_const.sub hφc.continuousOn)
          fun r hr => (sub_pos.2 (hlt r hr).2).ne'
      · exact (div_pos (hlt r hr).1 (sub_pos.2 (hlt r hr).2)).ne'
  refine hlast s' hss' (hτI t).2 l' hl'c (fun r hr => by simp only [hl', ite_eq_left hr.2])
    fun r hr => ?_
  by_cases hrs : r ≤ s
  · have h3 := hlr r ⟨hr.1, hrs⟩
    simp only [hl', ite_eq_left hrs]
    exact h3
  have hrs' : r ∈ Icc s s' := ⟨(not_le.1 hrs).le, hr.2⟩
  obtain ⟨v, hv, hvr⟩ := hsurj r hrs'
  have h3 : l' r = A.pos v := by rw [hafter r hrs', ← hvr, hinv]
  have huv : u < v := by
    refine lt_of_le_of_ne hv.1 fun h => hrs ?_
    rw [← hvr, ← h, hτu]
  rw [h3, ← hvr]
  exact ⟨hDeq ▸ hstays v ⟨huv, hv.2⟩, hrunτ v⟩

end IGBlueprint.Lib.N34_4
