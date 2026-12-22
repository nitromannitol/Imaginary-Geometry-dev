import IGBlueprint.Lib.N43_5FinTwC
import IGBlueprint.Lib.N43_5FinGluA
import IGBlueprint.Lib.N2_3Obs

/-!
# Node 43.5: what an arm and its frame know of each other

`mark`: the part of an arm (its ray and its stopped second stage) with values in a standard space. The remaining lemmas say which of the
records ray, first arc, code of the frame, landing side and size are functions of each other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N42_1Fin (RC)

variable {K : ℝ} {w : Word} {z : ℂ} {s : Side}

/-- The ray and the stopped second stage of an arm. -/
def mark (m : MatchedArm) : RayStd × RC := (encR m.incoming, N42_1Fin.encR ((N2_3.optCode m.restart).2.2, false))

theorem mea_mark : Measurable mark := by
  have h : Measurable fun a : MatchedArm => (a.incoming, a.gap, a.restart, a.path, a.finalGap) := comap_measurable _
  exact (measurable_encR.comp h.fst).prodMk (N42_1Fin.measurable_encR.comp
    ((measurable_snd.comp (measurable_snd.comp (N2_3.measurable_optCode.comp h.snd.snd.fst))).prodMk measurable_const))

theorem arm_inc (a : ArmInput) (s : Side) : (arm flip a s).incoming = a.incoming s := by unfold arm; dsimp only; split_ifs <;> rfl

theorem ae_dec (hK : 8 ≤ K) (hz : z ∈ H) (s : Side) :
    ∀ᵐ h ∂(w.unsigned K).law, decR (encR ((inp K w z h).incoming s)) = (inp K w z h).incoming s :=
  (N43_2Fin.ae_rg_half (θ := s.θ) (dual_flowing hK).1 (steps_valid K w) hz).mono fun _ hh => decR_encR fun n => (hh.adm n).good

/-- An event which is a function of a record. -/
theorem Det.exists_set {P : Measure HField} {D : Type} {d : HField → D} {s : Set HField} (h : Det P univ d fun h => h ∈ s) :
    ∃ S : Set D, ∀ᵐ h ∂P, h ∈ s ↔ d h ∈ S := by
  obtain ⟨a, a1, a2⟩ := h
  refine ⟨d '' (a ∩ s), a1.mono fun h hh => ⟨fun hs => ⟨h, ⟨hh, hs⟩, rfl⟩, ?_⟩⟩
  rintro ⟨h', ⟨h1, h2⟩, e⟩
  exact (iff_of_eq (a2 h' h1 h hh (mem_univ _) (mem_univ _) e)).1 h2

theorem lg_congr {h h' : HField} (R : Rays (inp K w z h)) (R' : Rays (inp K w z h')) (e : (inp K w z h).initial s = (inp K w z h').initial s) :
    Lg (inp K w z h) s ↔ Lg (inp K w z h') s := by
  cases s
  · have e : (inp K w z h).first = (inp K w z h').first := e
    show crit K < w.cum .right (value (inp K w z h).first.finish).re ↔ crit K < w.cum .right (value (inp K w z h').first.finish).re
    rw [e]
  · show crit K < w.swap.cum .right (value (mirrored flip (inp K w z h)).first.finish).re ↔
      crit K < w.swap.cum .right (value (mirrored flip (inp K w z h')).first.finish).re
    rw [R.mir, R'.mir, e]

/-- The first arc is a function of the mark. -/
theorem det_mark (hK : 8 ≤ K) (hz : z ∈ H) (s : Side) {G : HField → RayStd × RC} (hG : ∀ᵐ h ∂(w.unsigned K).law, G h = mark (arm flip (inp K w z h) s)) :
    Det (w.unsigned K).law univ G fun h => (inp K w z h).initial s := by
  refine Det.of_ae (Φ := fun p => Ray.limitPath hWin z (decR p.1)) ?_
  filter_upwards [hG, ae_dec (w := w) hK hz s] with h a1 a2 _
  rw [a1]; unfold mark; rw [arm_inc, a2]; rfl

/-- The landing side and the size are functions of the first arc. -/
theorem det_side (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) (β : Prop) :
    Det (w.unsigned K).law univ (fun h => (inp K w z h).initial s) fun h => h ∈ {h | (inp K w z h).land s ∉ s.ray ∧ (Lg (inp K w z h) s ↔ β)} := by
  refine ⟨{h | Rays (inp K w z h)}, rays_ae hK hw hz, fun h R h' R' _ _ e => propext ?_⟩
  have h1 : (inp K w z h).land s = (inp K w z h').land s := by dsimp only at e; unfold ArmInput.land; rw [e]
  show (_ ∉ _ ∧ (_ ↔ _)) ↔ (_ ∉ _ ∧ (_ ↔ _))
  rw [h1, lg_congr R R' e]

theorem det_right (s : Side) :
    Det (w.unsigned K).law univ (fun h => (inp K w z h).initial s) fun h => h ∈ {h | (inp K w z h).land s ∈ s.ray} :=
  ⟨univ, ae_of_all _ fun _ => mem_univ _, fun h _ h' _ _ _ e => by
    have h1 : (inp K w z h).land s = (inp K w z h').land s := by dsimp only at e; unfold ArmInput.land; rw [e]
    show ((inp K w z h).land s ∈ s.ray) = ((inp K w z h').land s ∈ s.ray)
    rw [h1]⟩

section Frame

variable {w' : Word} {z' : ℂ} {E : HField → HField} {ρ : ℂ → ℂ} {g : SphereMap}

/-- The first arc is a function of the code of the frame. -/
theorem det_cod (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (fr : Fr K w z s w' z' E ρ g) :
    Det (w.unsigned K).law univ (fun h => cod K w' z' (E h)) fun h => (inp K w z h).initial s := by
  refine Det.of_ae (Φ := fun p => (Ray.limitPath hWin z' (decR p)).map g) ?_
  filter_upwards [fr.first, ae_pull fr.tw.meas fr.tw.law (ae_facts h25 h27 hK fr.ends fr.up)] with h a1 a2 _
  rw [a2.dec, ← a1]; rfl

/-- The code of the frame is a function of the first arc. -/
theorem det_init (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (fr : Fr K w z s w' z' E ρ g) :
    Det (w.unsigned K).law univ (fun h => (inp K w z h).initial s) fun h => cod K w' z' (E h) := by
  obtain ⟨Ω₀, h1, h2⟩ := ae_ray h25 h27 hK fr.ends fr.up .left
  obtain ⟨r, τ, hs⟩ := fr.sym
  refine ⟨{h | E h ∈ Ω₀ ∧ (inp K w' z' (E h)).first.map g = (inp K w z h).initial s}, ?_, fun h hh h' hh' _ _ e => ?_⟩
  · filter_upwards [fr.first, ae_pull fr.tw.meas fr.tw.law h1] with h a b using ⟨b, a⟩
  · have h3 : (inp K w' z' (E h)).initial .left = (inp K w' z' (E h')).initial .left := by
      have h4 := congrArg (fun c : Curve => c.map g) (hh.2.trans (e.trans hh'.2.symm))
      rw [hs.map_map, hs.map_map] at h4; exact h4
    exact congrArg encR (h2 _ hh.1 _ hh'.1 h3)

theorem det_ray (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) :
    Det (w.unsigned K).law univ (fun h => (inp K w z h).initial s) fun h => (inp K w z h).incoming s := by
  obtain ⟨Ω₀, h1, h2⟩ := ae_ray h25 h27 hK hw hz s
  exact ⟨Ω₀, h1, fun h hh h' hh' _ _ e => h2 h hh h' hh' e⟩

end Frame

end IGBlueprint.Lib.N43_5Fin
