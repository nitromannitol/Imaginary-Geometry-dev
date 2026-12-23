import IGBlueprint.Lib.CoverDeck
import IGBlueprint.Lib.N72_8FinMirGeo
import IGBlueprint.Lib.N72_7FinKcaFld
import IGBlueprint.Lib.N59_2FinStem
import IGBlueprint.Lib.N69_2FinCht
import IGBlueprint.Lib.N21_2FinPull

/-!
# Node 72.8, the deck lemma: a chart one turn up

`up = coverShift 1`. `ph y`: the turn of the argument of the position from `y` to `up y`. For a chart `f` with the argument `a` the chart `up ∘ f` has the argument
`aU f a = a + 2 ph ∘ f`. `chord_up`, `lift_up`: it is a chart. `mark_up`, `cover_up`: the marks are the same, and the heights of the circle change by `-p.r + 2 χ ph`.
`passage_up`: at the critical weight the passage field changes by the constant `-π χ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (sh sh_mem den_ne shift_inj shift_neg' hasDerivAt_sh continuous_coverShift coverShift_zero coverShift_neg)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N72_6Fin (ne0)
open IGBlueprint.Lib.N72_6Fin.Car (padd padd_cont)
open IGBlueprint.Lib.N72_7Fin.Kca (turn_const)
open Mi (Wk eC wk_of)

/-- One turn up. -/
def up : SphereMap := coverShift 1

variable {p : ConeProfile} {x : DiskPair} {f : SphereMap} {a : ℂ → ℝ} {U : Region}

theorem up_cont : Continuous up := continuous_coverShift 1
theorem up_inj : Function.Injective up := shift_inj 1
theorem up_zero : up (pt 0) = pt 0 := coverShift_zero 1
theorem up_pt {v : ℂ} (hv : 1 - 2 * π * v ≠ 0) : up (pt v) = pt (sh 1 v) := by
  refine N59_2Fin.shift_eq 1 ?_; push_cast; simpa using hv
theorem up_H {v : ℂ} (hv : v ∈ H) : up (pt v) = pt (sh 1 v) := N59_2Fin.shift_H 1 hv
theorem sh_H {v : ℂ} (hv : v ∈ H) : sh 1 v ∈ H := sh_mem 1 hv

theorem up_cone (y : Sph) : coneProjection (up y) = coneProjection y := congrArg (dilation (-1)) (CoverDeck.coverDisk_shift Complex.I 1 y)

theorem up_half {y : Sph} (hy : y ∈ half) : up y ∈ half := by
  obtain ⟨v, hv, rfl⟩ := hy
  rw [up_H hv]; exact ⟨_, sh_H hv, rfl⟩

theorem up_half_iff {y : Sph} : up y ∈ half ↔ y ∈ half := by
  refine ⟨fun h => ?_, up_half⟩
  obtain ⟨v, hv, e⟩ := h
  have h1 : coverShift (-1) (pt v) = pt (sh (-1) v) := N59_2Fin.shift_H (-1) hv
  have h2 : y = coverShift (-1) (pt v) := by rw [e]; exact (coverShift_neg 1 y).symm
  rw [h2, h1]; exact ⟨_, sh_mem (-1) hv, rfl⟩

theorem up_surj : Function.Surjective up := fun y => ⟨coverShift (-1) y, shift_neg' 1 y⟩

def upHomeo : Sph ≃ₜ Sph where
  toFun := up
  invFun := coverShift (-1)
  left_inv := coverShift_neg 1
  right_inv := shift_neg' 1
  continuous_toFun := up_cont
  continuous_invFun := continuous_coverShift _

theorem up_front {y : Sph} (h : y ∈ frontier half) : up y ∈ frontier half := by
  have h1 : (upHomeo : Sph → Sph) '' half = half := by
    ext z
    obtain ⟨w, rfl⟩ := up_surj z
    exact ⟨by rintro ⟨v, hv, e⟩; exact (up_inj e) ▸ up_half hv, fun h => ⟨w, up_half_iff.1 h, rfl⟩⟩
  have h2 := upHomeo.image_frontier half
  rw [h1] at h2
  rw [← h2]; exact ⟨y, h, rfl⟩

/-- A real point which goes to a finite point, one turn up. -/
theorem up_real {t t' : ℝ} (h : up (realPt t) = realPt t') : t' = 0 ∧ t = 0 ∨ t ≠ 0 ∧ t' ≠ 0 ∧ -1 / t' = -1 / t + 2 * π := by
  by_cases h0 : t = 0
  · rw [h0, show realPt 0 = pt 0 by simp [realPt], up_zero] at h
    have : (0 : ℂ) = t' := OnePoint.coe_injective h
    exact Or.inl ⟨by exact_mod_cast this.symm, h0⟩
  have h1 : 1 - 2 * π * (t : ℂ) ≠ 0 := fun h1 => by
    have h2 : up (realPt t) = pole := by
      show exchange (translate (fullTurn * ((1 : ℤ) : ℂ)) (exchange (pt (t : ℂ)))) = pole
      rw [N59_2Fin.exchange_of_ne (by exact_mod_cast h0), N59_2Fin.translate_pt]
      have h3 : (-(t : ℂ)⁻¹ + fullTurn * ((1 : ℤ) : ℂ)) = 0 := by
        have h4 : (t : ℂ) ≠ 0 := by exact_mod_cast h0
        unfold fullTurn; push_cast; field_simp; linear_combination -h1
      rw [h3, N59_2Fin.exchange_zero]
    rw [h2] at h
    exact OnePoint.infty_ne_coe _ h
  have h2 : ((t : ℂ) / (1 - 2 * π * t)) = t' := by
    have h3 := (up_pt h1).symm.trans h
    have h4 : sh 1 (t : ℂ) = (t' : ℂ) := OnePoint.coe_injective h3
    unfold sh at h4; simpa using h4
  have h3 : t / (1 - 2 * π * t) = t' := by exact_mod_cast h2
  have h4 : 1 - 2 * π * t ≠ 0 := by exact_mod_cast h1
  have h5 : t' ≠ 0 := by rw [← h3]; exact div_ne_zero h0 h4
  refine Or.inr ⟨h0, h5, ?_⟩
  rw [← h3]; field_simp; ring

/-! ### Marks and heights -/

theorem lap_up {t t' : ℝ} (h : up (realPt t) = realPt t') (h0 : t ≠ 0) : coverLap t' = coverLap t + 1 := by
  rcases up_real h with ⟨-, h1⟩ | ⟨-, -, h1⟩
  · exact absurd h1 h0
  have hF := N72_6Fin.Cel.turn_pos
  have h2 := N72_6Fin.Cel.lap_eq t
  have h3 := N72_6Fin.Cel.lap_eq t'
  have h4 : fullTurn * (coverLap t' - (coverLap t + 1)) = 0 := by rw [mul_sub, h3, h1, mul_add, h2]; unfold fullTurn; ring
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact absurd h5 hF.ne'
  · linarith

theorem mark_up {t t' : ℝ} (h : up (realPt t) = realPt t') : p.realMark t' ↔ p.realMark t := by
  rcases up_real h with ⟨h1, h2⟩ | ⟨h0, h0', -⟩
  · rw [h1, h2]
  have h3 := lap_up h h0
  constructor
  · rintro (h4 | ⟨j, b, hb, e⟩)
    · exact absurd h4 h0'
    · exact Or.inr ⟨j - 1, b, hb, by push_cast; linarith⟩
  · rintro (h4 | ⟨j, b, hb, e⟩)
    · exact absurd h4 h0
    · exact Or.inr ⟨j + 1, b, hb, by push_cast; linarith⟩

theorem cover_up {t t' : ℝ} (h : up (realPt t) = realPt t') (h0 : t ≠ 0) :
    p.coverHeight t' = p.coverHeight t - p.r + 2 * chi (dual p.K) * ((t' : ℂ).arg - (t : ℂ).arg) := by
  have hF := N72_6Fin.Cel.turn_pos
  have h1 := lap_up h h0
  have e1 : ∀ y : ℝ, fullTurn * y / fullTurn = y := fun y => by field_simp
  unfold ConeProfile.coverHeight
  simp only [e1]
  rw [h1, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]
  have e2 : fullTurn * (coverLap t + ((1 : ℤ) : ℝ)) - fullTurn * ((⌊coverLap t⌋ + 1 : ℤ) : ℝ) = fullTurn * coverLap t - fullTurn * (⌊coverLap t⌋ : ℝ) := by push_cast; ring
  rw [e2]; push_cast; ring

/-! ### The turn of the argument -/

/-- The turn of the argument of the position. -/
def ph (y : Sph) : ℝ := (value (up y)).arg - (value y).arg

/-- The argument of the chart one turn up. -/
def aU (f : SphereMap) (a : ℂ → ℝ) (z : ℂ) : ℝ := a z + 2 * ph (f (pt z))

theorem value_at (z : ℂ) : ContinuousAt value (pt z) := OnePoint.continuousAt_coe.2 (by
  have h : (value ∘ fun x : ℂ => (x : OnePoint ℂ)) = id := rfl
  rw [h]; exact continuousAt_id)

/-- The turn is continuous in the closed half-plane, off `0` and off the poles. -/
theorem ph_cont {w w' : ℂ} (h : 0 ≤ w.im) (h0 : w ≠ 0) (e : up (pt w) = pt w') : ContinuousWithinAt ph (closure half) (pt w) := by
  have h1 : pt w' ∈ closure half := by
    rw [← e]; exact map_mem_closure up_cont (N4_5.pt_mem_closure_half h) fun _ hy => up_half hy
  have h1' : 0 ≤ w'.im := N27_4Fin.closure_half_im' h1
  have h0' : w' ≠ 0 := fun h2 => h0 (by
    rw [h2, ← up_zero] at e; exact OnePoint.coe_injective (up_inj e))
  have key : ∀ {g : SphereMap} {v : ℂ}, Continuous g → (∀ y ∈ closure half, g y ∈ closure half) → g (pt w) = pt v → 0 ≤ v.im → v ≠ 0 →
      ContinuousWithinAt (fun y => (value (g y)).arg) (closure half) (pt w) := fun {g v} hg hm ev hv hv0 => by
    have k1 : ContinuousAt (fun y => value (g y)) (pt w) :=
      ContinuousAt.comp (g := value) (f := g) (by rw [ev]; exact value_at v) hg.continuousAt
    have k3 : value (g (pt w)) = v := by rw [ev]; rfl
    have k2 : Tendsto (fun y => value (g y)) (𝓝[closure half] (pt w)) (𝓝[{z | 0 ≤ z.im}] v) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := k1.continuousWithinAt (s := closure half); rw [ContinuousWithinAt, k3] at this; exact this
      · have k4 : ∀ᶠ y in 𝓝[closure half] (pt w), g y ≠ pole :=
          (hg.continuousAt.eventually (isOpen_ne.mem_nhds (by rw [ev]; exact OnePoint.coe_ne_infty _))).filter_mono nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, k4] with y hy hy'
        have k5 := hm y hy
        rw [← N17_2Chart.pt_value hy'] at k5
        exact N27_4Fin.closure_half_im' k5
    have k6 := (N57_2Fin.arg_cl hv hv0).tendsto.comp k2
    rw [ContinuousWithinAt, k3]; exact k6
  exact (key up_cont (fun y hy => map_mem_closure up_cont hy fun _ h => up_half h) e h1' h0').sub (key continuous_id (fun y hy => hy) rfl h h0)

theorem ph_arg {v : ℂ} (hv : v ∈ H) : ArgOf (ph (pt v)) (sh 1 v / v) := by
  have h1 : value (up (pt v)) = sh 1 v := by rw [up_H hv]; rfl
  show ArgOf ((value (up (pt v))).arg - v.arg) _
  rw [h1]
  exact N27_1Fin.argOf_div' (N27_3Fin.argOf_arg (ne0 (sh_H hv))) (N27_3Fin.argOf_arg (ne0 hv))

/-! ### The chart -/

theorem chord_up (h : ChordChart f U (f (pt 0)) (f pole)) (hU : U ⊆ half) : ChordChart (up ∘ f) (up '' U) ((up ∘ f) (pt 0)) ((up ∘ f) pole) := by
  obtain ⟨⟨⟨hH, hR, hb, hc0, hd⟩, hc⟩, -, -⟩ := h
  have hc' : ContinuousOn (up ∘ f) (closure half) := up_cont.comp_continuousOn hc
  refine ⟨⟨⟨hH, ⟨upHomeo.isOpenMap _ hR.1, hR.2.image _ up_cont.continuousOn⟩, up_inj.injOn.bijOn_image.comp hb, hc'.mono subset_closure, fun z hz _ => ?_⟩, hc'⟩, rfl, rfl⟩
  have hz' : pt z ∈ half := hz
  obtain ⟨v, hv, e⟩ := hU (hb.mapsTo hz')
  have h1 := hd z hz fun h => Mi.pole_half (h ▸ hU (hb.mapsTo hz'))
  have h2 : localCoord f z = v := by show value (f (pt z)) = v; rw [← e]; rfl
  have h3 : ∀ᶠ y in 𝓝 z, localCoord (up ∘ f) y = sh 1 (localCoord f y) := by
    filter_upwards [N1_1.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz')] with y hy
    obtain ⟨v', hv', e'⟩ := hU (hb.mapsTo ⟨y, hy, rfl⟩)
    show value (up (f (pt y))) = sh 1 (value (f (pt y)))
    rw [← e', up_H hv']; rfl
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h3
  exact DifferentiableAt.comp (f := localCoord f) z (by rw [h2]; exact (hasDerivAt_sh 1 (den_ne 1 hv)).differentiableAt) h1

theorem inj_up (hi : InjOn coneProjection U) : InjOn coneProjection (up '' U) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
  rw [up_cone, up_cone] at e
  rw [hi hz hw e]

theorem lc_up (h : Wk f) {z : ℂ} (hz : z ∈ H) : localCoord (up ∘ f) z = sh 1 (localCoord f z) := by
  show value (up (f (pt z))) = _
  rw [h.pt z hz, up_H (h.maps hz)]; rfl

theorem ph_contH (h : Wk f) : ContinuousOn (fun z => ph (f (pt z))) H := by
  have h1 : ContinuousOn (fun z => (localCoord (up ∘ f) z).arg - (localCoord f z).arg) H := by
    have h2 : ContinuousOn (localCoord (up ∘ f)) H := by
      refine ContinuousOn.congr (f := fun z => sh 1 (localCoord f z)) (fun z hz => ?_) fun z hz => lc_up h hz
      exact ContinuousAt.comp_continuousWithinAt (g := sh 1) (hasDerivAt_sh 1 (den_ne 1 (h.maps hz))).continuousAt (h.diff.continuousOn z hz)
    exact (N57_2Fin.arg_contH.comp h2 fun z hz => by rw [lc_up h hz]; exact sh_H (h.maps hz)).sub (N57_2Fin.arg_contH.comp h.diff.continuousOn h.maps)
  exact h1

theorem lift_up (h : Wk f) (ha : Lift H (localCoord f) a) : Lift H (localCoord (up ∘ f)) (aU f a) := by
  refine ⟨ha.1.add (continuousOn_const.mul (ph_contH h)), fun z hz => ?_⟩
  have hv := h.maps hz
  have h1 : HasDerivAt (localCoord f) (deriv (localCoord f) z) z := (h.diff.differentiableAt (N1_1.isOpen_H.mem_nhds hz)).hasDerivAt
  have h2 := (hasDerivAt_sh 1 (den_ne 1 hv)).comp z h1
  have h3 : localCoord (up ∘ f) =ᶠ[𝓝 z] sh 1 ∘ localCoord f := by
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with y hy using lc_up h hy
  rw [h3.deriv_eq, h2.deriv]
  have h4 := ph_arg hv
  rw [← h.pt z hz] at h4
  have h5 := N27_3Fin.argOf_mul (N27_3Fin.argOf_mul h4 h4) (ha.2 z hz)
  have h6 : localCoord f z ≠ 0 := ne0 hv
  have h7 := den_ne 1 hv
  convert h5 using 1
  · unfold aU; ring
  · unfold sh; field_simp

/-! ### The field -/

theorem turn_up {v : ℂ} (hv : v ∈ H) : coverTurn (sh 1 v) = coverTurn v + (2 * π : ℝ) * Complex.I := by
  have h1 := ne0 hv
  have h2 := den_ne 1 hv
  unfold coverTurn sh
  push_cast at h2 ⊢
  field_simp
  ring

theorem eC_up (h : Wk f) {z : ℂ} (hz : z ∈ H) : eC (up ∘ f) z = eC f z := by
  unfold eC
  rw [lc_up h hz, turn_up (h.maps hz), Complex.exp_add]
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

theorem padd_up (hK : 0 < p.K) (hc : p.c = crit p.K) (h : Wk f) {z : ℂ} (hz : z ∈ H) :
    padd p (up ∘ f) (aU f a) z = padd p f a z - π * chi (dual p.K) := by
  have h1 := turn_const hK hc
  have h2 : ph (f (pt z)) = (sh 1 (localCoord f z)).arg - (localCoord f z).arg := by
    unfold ph; rw [show value (up (f (pt z))) = localCoord (up ∘ f) z from rfl, lc_up h hz]; rfl
  have h3 : ((2 * π : ℝ) * Complex.I).im = 2 * π := by simp
  have h4 : ((2 * π : ℝ) * Complex.I).re = 0 := by simp
  unfold padd aU
  simp only
  rw [lc_up h hz, turn_up (h.maps hz), Complex.add_im, Complex.add_re, h3, h4, h2]
  linear_combination -h1

/-- **At the critical weight the passage field one turn up is lower by the constant `π χ`.** -/
theorem passage_up (hK : 0 < p.K) (hc : p.c = crit p.K) (h : Wk f) (h' : Wk (up ∘ f)) (ha : ContinuousOn a H) :
    passageField p x (up ∘ f) (aU f a) = shift (passageField p x f a) (-(π * chi (dual p.K))) := by
  rw [h.field, h'.field]
  have h1 := N21_2Fin.pullAdd_shift (U := dWin) (V := hWin) h.ediff h.inj h.disc (padd_cont (p := p) h.diff h.maps ha) 0 (π * chi (dual p.K))
    (g' := fun z => padd p f a z - π * chi (dual p.K)) (fun _ _ => rfl) (-x.2)
  rw [zero_sub, N25_2Pin.shift_zero] at h1
  rw [← h1]
  exact N21_2Fin.pullAdd_congr_window _ (fun z hz => eC_up h hz) fun z hz => padd_up hK hc h hz

end IGBlueprint.Lib.N72_8Fin.Dck
