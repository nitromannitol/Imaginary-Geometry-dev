import IGBlueprint.Lib.N43_4FinWrg

/-!
# Node 43.4: the fibres of a wrong landing

`slit_fibres`: the conditional laws of the field given the first ray of the positive colour, on the event of a wrong landing. On each
fibre the slit is one fixed slit `l`, and the field in it has the law of the lowered outgoing steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR decR_encR)
open IGBlueprint.Lib.N43_1Fin (given_all)

variable {K : ℝ} {w : Word} {z : ℂ}

/-- The data of one fibre: a typical field `h` of it and the slit. -/
structure Fib (K : ℝ) (w : Word) (z : ℂ) (Q : Measure HField) (h : HField) (l : ArmSlit) : Prop where
  arc : Arc (inp K w z h)
  valid : l.valid (inp K w z h)
  steps : (l.steps (inp K w z h)).valid
  ready : (l.word (inp K w z h)).ready
  neg : w.cum .right (inp K w z h).x < 0
  law : HasLawOn Q (fun x => shift (l.actual (inp K w z x)) (-(pang * chi (dual K)))) (low l (inp K w z h)).law
  all : ∀ᵐ x ∂Q, Arc (inp K w z x) ∧ l.valid (inp K w z x) ∧ (inp K w z x).slit = l

theorem fib_of {Q : Measure HField} [IsProbabilityMeasure Q] {γ : Ray} {W : Ray → Word} {T : Ray → ArmSlit} (hk : flowing (dual K))
    (a2 : ∀ᵐ h ∂Q, Rst.ray K w z h = γ) (a3 : HasLawOn Q (fun h => (T (Rst.ray K w z h)).actual (inp K w z h)) ((W γ).field (dual K)))
    (b1 : ∀ᵐ h ∂Q, T (Rst.ray K w z h) = (inp K w z h).slit ∧ W (Rst.ray K w z h) = (inp K w z h).slit.word (inp K w z h))
    (b2 : ∀ᵐ h ∂Q, Known (inp K w z h)) (b3 : ∀ᵐ h ∂Q, Wrong (inp K w z h)) {p : HField → Prop} (hp : ∀ᵐ h ∂Q, p h) :
    ∃ h l, p h ∧ Fib K w z Q h l := by
  obtain ⟨h, c0, c1, c2, c3, c4⟩ := (a2.and (b1.and (b2.and (b3.and hp)))).exists
  have e : T γ = (inp K w z h).slit := by rw [← c0]; exact c1.1
  have hs : ((T γ).steps (inp K w z h)).valid := by rw [e]; exact c2.2.2.1
  have ew : W γ = (T γ).word (inp K w z h) := by rw [← c0, c1.2, c1.1]
  rw [ew] at a3
  have h0 : (fun x => (T (Rst.ray K w z x)).actual (inp K w z x)) =ᵐ[Q] fun x => (T γ).actual (inp K w z x) :=
    a2.mono fun x hx => by show (T (Rst.ray K w z x)).actual _ = _; rw [hx]
  have a3' : HasLawOn Q (fun x => (T γ).actual (inp K w z x)) (((T γ).word (inp K w z h)).field (dual K)) :=
    ⟨a3.1.congr h0, by rw [← a3.2]; exact (Measure.map_congr h0).symm⟩
  refine ⟨h, T γ, c4, c2.1, by rw [e]; exact c2.2.1, hs, by rw [e]; exact c2.2.2.2, c3.2, low_law (a := inp K w z h) hk hs a3', ?_⟩
  filter_upwards [a2, b1, b2] with x x0 x1 x2
  have e' : T γ = (inp K w z x).slit := by rw [← x0]; exact x1.1
  exact ⟨x2.1, by rw [e']; exact x2.2.1, e'.symm⟩

/-- **The fibres.** -/
theorem slit_fibres (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∃ Q : RayStd → Measure HField, Given (wr K w z) (fun h => encR (Rst.ray K w z h)) id Q ∧
      ∀ᵐ s ∂(wr K w z).map (fun h => encR (Rst.ray K w z h)), ∀ p : HField → Prop, (∀ᵐ x ∂Q s, p x) → ∃ h l, p h ∧ Fib K w z (Q s) h l := by
  have hk := dual_flowing hK
  have hb := steps_valid K w
  have hE := null_wrong hK w hz
  have hprob : IsProbabilityMeasure (w.unsigned K).law := N43_2Fin.isProb_law hk.1 hb
  have hfin : IsFiniteMeasure (wr K w z) := by unfold wr; infer_instance
  have hac : wr K w z ≪ (w.unsigned K).law := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  obtain ⟨W, T, hG, hWT⟩ := hR K w z hK hw hz
  have hr : ∀ᵐ h ∂wr K w z, decR (encR (Rst.ray K w z h)) = Rst.ray K w z h :=
    hac ((N43_2Fin.ae_rg_half (θ := Side.θ .left) hk.1 hb hz).mono fun h hh => decR_encR fun n => (hh.adm n).good)
  have hG' : Given (wr K w z) (Rst.ray K w z) (fun h => (T (Rst.ray K w z h)).actual (inp K w z h)) fun γ => (W γ).field (dual K) := hG
  have hWT' : ∀ᵐ h ∂wr K w z, T (Rst.ray K w z h) = (inp K w z h).slit ∧
    W (Rst.ray K w z h) = (inp K w z h).slit.word (inp K w z h) := hWT
  obtain ⟨Q, hQ, hF⟩ := exists_fiber hG' hr
  have hW : ∀ᵐ h ∂wr K w z, Wrong (inp K w z h) := ae_restrict_mem₀ hE
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [hF, given_all hQ hWT', given_all hQ ((ae_reach R hR hK hw hz ∅).mono fun _ h => h.1), given_all hQ hW]
    with s ⟨a1, a2, a3⟩ b1 b2 b3 p hp
  exact fib_of hk.1 a2 a3 b1 b2 b3 hp

end IGBlueprint.Lib.N43_4Fin
