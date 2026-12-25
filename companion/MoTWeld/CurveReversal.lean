import MoTWeld.BankTimes
import IGBlueprint.Lib.N28_4Tail

/-!
# The change of time between a curve and its reversal

`Turn A θ η`: `θ` and `η` are inverse decreasing changes of time of `[0,1]` with `A.rev.run (θ t) = A.run t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint

namespace MoT.Weld.Reversal

local notation "I" => unitInterval

/-- The change of time `θ` from `A` to `A.rev` with its inverse `η`. -/
structure Turn (A : Curve) (θ η : ℝ → ℝ) : Prop where
  contθ : Continuous θ
  contη : Continuous η
  antiθ : StrictAntiOn θ I
  antiη : StrictAntiOn η I
  mapsθ : MapsTo θ I I
  mapsη : MapsTo η I I
  ηθ : ∀ t ∈ I, η (θ t) = t
  θη : ∀ t ∈ I, θ (η t) = t
  run : ∀ t ∈ I, A.rev.run (θ t) = A.run t

theorem exists_turn {A : Curve} (hA : S13C0.OnceDense A) : ∃ θ η, Turn A θ η := by
  have hc : Continuous fun s : ℝ => A.run (1 + (0 - 1) * s) :=
    (Lib.N17_2Window.continuous_run A).comp (by fun_prop)
  obtain ⟨φ, hφ⟩ := Lib.N28_4.run_param_of_noPause (F := fun s => A.run (1 + (0 - 1) * s)) hc.continuousOn (by
    intro x y hxy h
    have hx := x.2
    have hy := y.2
    have hxy' : (x : ℝ) < y := hxy
    obtain ⟨t, ht, h1⟩ := hA (1 - y) (1 - x) (by linarith [hy.2]) (by linarith) (by linarith [hx.1])
    have a1 := h ⟨1 - t, by linarith [ht.2, hx.1], by linarith [ht.1, hy.2]⟩ ⟨by
      show (x : ℝ) ≤ 1 - t
      linarith [ht.2], by
      show 1 - t ≤ (y : ℝ)
      linarith [ht.1]⟩
    simp only at a1
    have a2 := h1 (1 + (0 - 1) * x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by
      rw [← a1]; congr 1; ring)
    linarith [ht.2])
  have hr : ∀ t : I, A.rev.run t = A.run (1 - φ t) := fun t => by
    have := hφ t
    rw [show (1 : ℝ) - φ t = 1 + (0 - 1) * φ t by ring]
    exact this
  have hsub : ∀ {t : ℝ}, t ∈ I → 1 - t ∈ I := fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t => φ.symm (projIcc 0 1 zero_le_one (1 - t)), fun t => 1 - φ (projIcc 0 1 zero_le_one t), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp (φ.symm.continuous.comp (continuous_projIcc.comp (by fun_prop)))
  · exact continuous_const.sub (continuous_subtype_val.comp (φ.continuous.comp continuous_projIcc))
  · intro s hs t ht hst
    show ((φ.symm _ : I) : ℝ) < φ.symm _
    rw [projIcc_of_mem _ (hsub hs), projIcc_of_mem _ (hsub ht)]
    exact φ.symm.strictMono (show (1 - t : ℝ) < 1 - s by linarith)
  · intro s hs t ht hst
    show 1 - ((φ _ : I) : ℝ) < 1 - φ _
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht]
    have : ((φ ⟨s, hs⟩ : I) : ℝ) < φ ⟨t, ht⟩ := φ.strictMono (show s < t from hst)
    linarith
  · exact fun t _ => (φ.symm _).2
  · exact fun t _ => hsub (φ _).2
  · intro t ht
    show 1 - ((φ (projIcc 0 1 _ ((φ.symm _ : I) : ℝ)) : I) : ℝ) = t
    rw [projIcc_val, OrderIso.apply_symm_apply, projIcc_of_mem _ (hsub ht)]
    simp
  · intro t ht
    show ((φ.symm (projIcc 0 1 _ (1 - (1 - ((φ _ : I) : ℝ)))) : I) : ℝ) = t
    rw [sub_sub_cancel, projIcc_val, OrderIso.symm_apply_apply, projIcc_of_mem _ ht]
  · intro t ht
    show A.rev.run ((φ.symm _ : I) : ℝ) = _
    rw [hr, OrderIso.apply_symm_apply, projIcc_of_mem _ (hsub ht)]
    simp

namespace Turn

variable {A : Curve} {θ η : ℝ → ℝ}

theorem inj (T : Turn A θ η) : InjOn θ I := T.antiθ.injOn

theorem run' (T : Turn A θ η) {t : ℝ} (ht : t ∈ I) : A.rev.run t = A.run (η t) := by
  rw [← T.run _ (T.mapsη ht), T.θη t ht]

theorem openθ (T : Turn A θ η) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : θ t ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have h : t ∈ I := Ioo_subset_Icc_self ht
  exact ⟨(T.mapsθ h1).1.trans_lt (T.antiθ h h1 ht.2), (T.antiθ h0 h ht.1).trans_le (T.mapsθ h0).2⟩

theorem openη (T : Turn A θ η) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : η t ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have h : t ∈ I := Ioo_subset_Icc_self ht
  exact ⟨(T.mapsη h1).1.trans_lt (T.antiη h h1 ht.2), (T.antiη h0 h ht.1).trans_le (T.mapsη h0).2⟩

/-- The time change carries the bank `(a, b)` to `(θ b, θ a)`. -/
theorem image_Ioo (T : Turn A θ η) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : θ '' Ioo a b = Ioo (θ b) (θ a) := by
  have hs : Ioo a b ⊆ I := fun t ht => ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨T.antiθ (hs ht) hb ht.2, T.antiθ ha (hs ht) ht.1⟩
  · intro hx
    have hxI : x ∈ I := ⟨(T.mapsθ hb).1.trans hx.1.le, hx.2.le.trans (T.mapsθ ha).2⟩
    refine ⟨η x, ⟨?_, ?_⟩, T.θη x hxI⟩
    · have := T.antiη hxI (T.mapsθ ha) hx.2
      rwa [T.ηθ a ha] at this
    · have := T.antiη (T.mapsθ hb) hxI hx.1
      rwa [T.ηθ b hb] at this

theorem onceDense (T : Turn A θ η) (hA : S13C0.OnceDense A) : S13C0.OnceDense A.rev := by
  intro a b ha hab hb
  have ma : a ∈ I := ⟨ha, hab.le.trans hb⟩
  have mb : b ∈ I := ⟨ha.trans hab.le, hb⟩
  obtain ⟨t, ht, h⟩ := hA (η b) (η a) (T.mapsη mb).1 (T.antiη ma mb hab) (T.mapsη ma).2
  have mt : t ∈ I := ⟨(T.mapsη mb).1.trans ht.1.le, ht.2.le.trans (T.mapsη ma).2⟩
  refine ⟨θ t, ?_, fun u hu e => ?_⟩
  · have := mem_image_of_mem θ ht
    rwa [T.image_Ioo (T.mapsη mb) (T.mapsη ma), T.θη a ma, T.θη b mb] at this
  · rw [T.run t mt, T.run' hu] at e
    rw [← h _ (T.mapsη hu) e, T.θη u hu]

theorem repeated (T : Turn A θ η) : θ ⁻¹' repeatedTimes A.rev ∩ I = repeatedTimes A := by
  rw [repeatedTimes_eq, repeatedTimes_eq]
  ext t
  constructor
  · rintro ⟨⟨-, u, hu, hne, e⟩, ht⟩
    refine ⟨ht, η u, T.mapsη hu, fun h => hne ?_, ?_⟩
    · rw [← h, T.θη u hu]
    · rw [← T.run' hu, e, T.run t ht]
  · rintro ⟨ht, u, hu, hne, e⟩
    exact ⟨⟨T.mapsθ ht, θ u, T.mapsθ hu, fun h => hne (T.inj hu ht h), by rw [T.run u hu, T.run t ht, e]⟩, ht⟩

end Turn

end MoT.Weld.Reversal
