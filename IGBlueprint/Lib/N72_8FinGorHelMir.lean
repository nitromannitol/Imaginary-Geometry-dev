import IGBlueprint.Lib.N72_8FinMir
import IGBlueprint.Lib.N72_8FinSta
import IGBlueprint.Lib.N72_8FinGorHelDefs

/-!
# Node 72.8: from the pair to the reflected pair

`refl_inv`: the reflection of the field is an involution. `seen_mir`: a curve which is seen in the pair is seen, mirrored, in the reflected pair (`Mi.pas_mir` for the reflected
profile). `signed_mir`: if two fields agree on a window, the reflected fields agree on the mirrored window. `ahead_mir`: `Ahead` for mirrored curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N8_4Fin (mir mir_mir)
open IGBlueprint.Lib.N72_3Fin (reflected reverseDriver cj cj_pt)
open IGBlueprint.Lib.N72_4Fin (mf mf_apply mf_unique ct ct_apply regular_const)
open IGBlueprint.Lib.N72_5Fin (Reflects WalkTests)
open IGBlueprint.Lib.N72_6Fin (Clear)
open Mi (Pas pas_mir mS mir_eq part_mir refl_refl fM_real front_mir)

variable {p : ConeProfile} {x y : DiskPair} {g g' : DiskField}

theorem refl_iff : Reflects p x g ↔ g = mf (3 * period (dual p.K) / 2) x.2 := by
  refine ⟨mf_unique, fun h φ => ?_⟩
  rw [h, mf_apply, ← regular_const, N76_1Reflection.conj_asTest N76_1Reflection.disk_conj]; rfl

theorem int_ct (φ : DiskTest) : ∫ z, ct φ z = ∫ z, φ z := by
  have h := N72_4Fin.against_ct (fun _ => 1) φ
  unfold against at h
  simpa using h

/-- **The reflection of the field is an involution.** -/
theorem refl_inv (h : Reflects p x g) : Reflects (reflected p) (reverseDriver p x.1, g) x.2 := by
  refine refl_iff.2 (ContinuousLinearMap.ext fun φ => Eq.symm ?_)
  refine (mf_apply _ _ φ).trans ?_
  have e : ct (ct φ) = φ := DFunLike.ext _ _ fun z => by rw [ct_apply, ct_apply, Complex.conj_conj]
  show -g (ct φ) + 3 * period (dual p.K) / 2 * _ = _
  rw [mf_unique h, mf_apply, e, int_ct]; ring_nf; rfl

/-- **A curve seen in the pair is seen, mirrored, in the reflected pair.** -/
theorem seen_mir (hp : (reflected p).good) (hg : Reflects p x g) {S : WalkTests} {s : Side} {X : Curve} {t : ℝ} (h : Seen p (mS S (dual p.K)) x s.opp X t) :
    Seen (reflected p) S (reverseDriver p x.1, g) s (X.map mirror) t := by
  obtain ⟨l, hl, r, hr, h⟩ := h
  refine ⟨l, hl, r, hr, ?_⟩
  refine pas_mir (p := reflected p) (x := (reverseDriver p x.1, g)) (g := x.2) (W := fun f O => ∀ y : ℝ, realPt y ∈ O → f (realPt y) ∈ frontier half) hp (refl_inv hg)
    (fun f O h y hy => ?_) ?_
  · rw [fM_real]
    refine front_mir (h (-y) ?_)
    have h1 : mirror (realPt y) ∈ O := hy
    rwa [N8_4Fin.mirror_real] at h1
  · rw [refl_refl, mir_eq, mir_eq, mir_mir]
    exact h

/-! ### The fields -/

/-- The window mirrored at the real line. -/
def cjW (V : Window) : Window := ⟨(fun z : ℂ => star z) ⁻¹' points V, V.isOpen.preimage continuous_star⟩

theorem cjW_sphere (V : Window) : onSphere (cjW V) = cj ⁻¹' onSphere V := by
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨star w, hw, rfl⟩
  · rintro ⟨w, hw, e⟩
    refine ⟨star w, ?_, ?_⟩
    · show star (star w) ∈ points V
      rwa [star_star]
    · rw [← cj_pt, e, N72_3Fin.cj_cj]

theorem cjW_disc (V : Window) : cjW V ⊓ dWin = cjW (V ⊓ dWin) := by
  have hD : ∀ z : ℂ, z ∈ points dWin ↔ star z ∈ points dWin := fun z => by
    rw [N46_3Fin.dpts]
    show z ∈ Metric.ball (0 : ℂ) 1 ↔ star z ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_star]
  refine TopologicalSpace.Opens.ext (Set.ext fun z => ?_)
  exact and_congr_right fun _ => hD z

/-- **Fields which agree on a window: the reflected ones agree on the mirrored window.** -/
theorem signed_mir (hx : Reflects p x g) (hy : Reflects p y g') {U : Window} (h : restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y)) :
    restrictField (cjW U ⊓ dWin) ((reflected p).signed (reverseDriver p x.1, g)) = restrictField (cjW U ⊓ dWin) ((reflected p).signed (reverseDriver p y.1, g')) := by
  have hW : U ⊓ dWin ≤ dWin := inf_le_right
  have hW' : cjW U ⊓ dWin ≤ dWin := inf_le_right
  have h1 := field_eq p hW h
  have e : ∀ z : DiskPair, (reflected p).signed z = z.2 + (reflected p).signed (default, 0) := fun z => by show z.2 + _ = z.2 + (0 + _); rw [zero_add]
  rw [e, e (reverseDriver p y.1, g'), N4_1.restrictField_add hW', N4_1.restrictField_add hW']
  refine congrArg (· + _) ?_
  refine ContinuousLinearMap.ext fun φ => ?_
  refine (N2_3R.restrictField_apply hW' _ φ).trans (Eq.trans ?_ (N2_3R.restrictField_apply hW' _ φ).symm)
  have hs : tsupport (ct (asTest dWin φ)) ⊆ points (U ⊓ dWin) := by
    have e1 : (ct (asTest dWin φ) : ℂ → ℝ) = fun z => φ (Complex.conjLIE z) := funext fun z => N4_7.asTest_apply hW' φ _
    rw [e1, show (fun z => φ (Complex.conjLIE z)) = (φ : ℂ → ℝ) ∘ Complex.conjLIE.toHomeomorph from rfl, tsupport_comp_eq_preimage]
    intro z hz
    have h2 : star z ∈ points (cjW U ⊓ dWin) := φ.tsupport_subset hz
    rw [cjW_disc] at h2
    have h3 : star (star z) ∈ points (U ⊓ dWin) := h2
    rwa [star_star] at h3
  have key : ∀ z : DiskPair, (-z.2) (ct (asTest dWin φ)) = -(z.2 (ct (asTest dWin φ))) := fun z => rfl
  let ψ : Test (U ⊓ dWin) := ⟨ct (asTest dWin φ), (ct (asTest dWin φ)).contDiff, (ct (asTest dWin φ)).hasCompactSupport, hs⟩
  have h3 : ∀ G : DiskField, G (ct (asTest dWin φ)) = restrictField (U ⊓ dWin) G ψ := fun G => (N29_8Prop.restrict_apply hW G fun _ => rfl).symm
  show g _ = g' _
  rw [mf_unique hx, mf_unique hy, mf_apply, mf_apply, ← key, ← key, h3, h3, h1]

/-! ### The curves -/

theorem mir_simple {X : Curve} (h : X.Simple) : (X.map mirror).Simple := by
  intro s hs t ht e
  rw [mir_eq, N9_4Fin.mir_run, N9_4Fin.mir_run] at e
  exact h hs ht (Mi.mirror_inj e)

theorem part_mirror {X Y : Curve} {t v t' v' : ℝ} (h : X.part t t' = Y.part v v') : (X.map mirror).part t t' = (Y.map mirror).part v v' := by
  rw [mir_eq, mir_eq, part_mir, part_mir, h]

theorem ahead_mir {X Y : Curve} {t v : ℝ} (h : Ahead (X.map mirror) (Y.map mirror) t v) : Ahead X Y t v := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  refine ⟨a, ha, b, hb, ?_⟩
  rw [mir_eq, mir_eq, part_mir, part_mir] at e
  have := congrArg mir e
  rwa [mir_mir, mir_mir] at this

theorem run_mirror (X : Curve) (t : ℝ) : (X.map mirror).run t = mirror (X.run t) := by rw [mir_eq, N9_4Fin.mir_run]

end IGBlueprint.Lib.N72_8Fin
