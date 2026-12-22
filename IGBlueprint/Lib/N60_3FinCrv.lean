import IGBlueprint.Lib.N60_3FinEnd
import IGBlueprint.Lib.N60_1FinRun
import IGBlueprint.S60ShoreData

/-!
# Node 60.3: a function which runs along a simple curve

`Along A f S`: on `S` the function `f` runs forward along `A`. It can be glued (`glue`), closed at the right end (`close`), and passes to a
tail of `A` and back (`to_tail`, `of_tail`). `suffix`: if `f` runs along `A` up to a point, then `f` and the rest of `A` form a tail of `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam ofFun_congr part_ofFun)

def Along (A : Curve) (f : ℝ → Sph) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, ∃ v ∈ Icc (0 : ℝ) 1, A.run v = f t) ∧
    ∀ t ∈ S, ∀ t' ∈ S, t < t' → ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1, A.run v = f t → A.run v' = f t' → v < v'

variable {A : Curve} {f : ℝ → Sph} {S S' : Set ℝ}

theorem Along.mono (h : Along A f S) (hS : S' ⊆ S) : Along A f S' :=
  ⟨fun t ht => h.1 t (hS ht), fun t ht t' ht' => h.2 t (hS ht) t' (hS ht')⟩

theorem along_of (hA : A.Simple) {τ : ℝ → ℝ} (h : ∀ t ∈ S, τ t ∈ Icc (0 : ℝ) 1 ∧ A.run (τ t) = f t) (hm : StrictMonoOn τ S) :
    Along A f S :=
  ⟨fun t ht => ⟨τ t, h t ht⟩, fun t ht t' ht' htt v hv v' hv' e e' => by
    rw [hA hv (h t ht).1 (e.trans (h t ht).2.symm), hA hv' (h t' ht').1 (e'.trans (h t' ht').2.symm)]; exact hm ht ht' htt⟩

theorem Along.time (h : Along A f S) : ∃ τ : ℝ → ℝ, (∀ t ∈ S, τ t ∈ Icc (0 : ℝ) 1 ∧ A.run (τ t) = f t) ∧ StrictMonoOn τ S := by
  choose! τ h1 h2 using h.1
  exact ⟨τ, fun t ht => ⟨h1 t ht, h2 t ht⟩, fun t ht t' ht' htt => h.2 t ht t' ht' htt _ (h1 t ht) _ (h1 t' ht') (h2 t ht) (h2 t' ht')⟩

theorem Along.glue (h : Along A f S) (h' : Along A f S') {m : ℝ} (hm : m ∈ S) (hm' : m ∈ S') (hS : S ⊆ Iic m) (hS' : S' ⊆ Ici m) :
    Along A f (S ∪ S') := by
  refine ⟨fun t ht => ht.elim (h.1 t) (h'.1 t), fun t ht t' ht' htt v hv v' hv' e e' => ?_⟩
  rcases ht with ht | ht <;> rcases ht' with ht' | ht'
  · exact h.2 t ht t' ht' htt v hv v' hv' e e'
  · obtain ⟨w, hw, ew⟩ := h.1 m hm
    rcases (show t ≤ m from hS ht).eq_or_lt with h1 | h1
    · exact h'.2 t (h1 ▸ hm') t' ht' htt v hv v' hv' e e'
    rcases (show m ≤ t' from hS' ht').eq_or_lt with h2 | h2
    · exact h.2 t ht t' (h2 ▸ hm) htt v hv v' hv' e e'
    · exact (h.2 t ht m hm h1 v hv w hw e ew).trans (h'.2 m hm' t' ht' h2 w hw v' hv' ew e')
  · have h1 : t' ≤ m := hS ht'
    have h2 : m ≤ t := hS' ht
    linarith
  · exact h'.2 t ht t' ht' htt v hv v' hv' e e'

theorem Along.close (hA : A.Simple) {a : ℝ} (ha : a < 1) (hf : ContinuousOn f (Icc a 1)) (h : Along A f (Ico a 1)) :
    Along A f (Icc a 1) := by
  obtain ⟨τ, hτ, hm⟩ := h.time
  have hlim : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := by
    refine ((hf 1 ⟨ha.le, le_rfl⟩).tendsto).mono_left ?_
    rw [← nhdsWithin_Ico_eq_nhdsLT ha]; exact nhdsWithin_mono _ Ico_subset_Icc_self
  have key : ∀ t ∈ Ico a 1, ∃ v ∈ Icc (0 : ℝ) 1, A.run v = f 1 ∧ τ t ≤ v := fun t ht => by
    refine lim_run (A := A) (τ := τ) (Ψ := f) (P := Ici (τ t)) isClosed_Ici ?_ hlim ?_
    · filter_upwards [Ico_mem_nhdsLT ha] with y hy; exact hτ y hy
    · filter_upwards [Ico_mem_nhdsLT ht.2] with y hy
      exact hm.monotoneOn ht ⟨ht.1.trans hy.1, hy.2⟩ hy.1
  refine ⟨fun t ht => ?_, fun t ht t' ht' htt v hv v' hv' e e' => ?_⟩
  · rcases ht.2.lt_or_eq with h1 | h1
    · exact h.1 t ⟨ht.1, h1⟩
    · obtain ⟨v, hv, e, -⟩ := key a ⟨le_rfl, ha⟩
      exact ⟨v, hv, by rw [h1]; exact e⟩
  · rcases ht'.2.lt_or_eq with h1 | h1
    · exact h.2 t ⟨ht.1, htt.trans h1⟩ t' ⟨ht'.1, h1⟩ htt v hv v' hv' e e'
    · subst h1
      obtain ⟨m, h2, h3⟩ := exists_between htt
      have hmI : m ∈ Ico a 1 := ⟨ht.1.trans h2.le, h3⟩
      have htI : t ∈ Ico a 1 := ⟨ht.1, htt⟩
      obtain ⟨w, hw, ew, hle⟩ := key m hmI
      rw [hA hv' hw (e'.trans ew.symm), hA hv (hτ t htI).1 (e.trans (hτ t htI).2.symm)]
      exact (hm htI hmI h2).trans_le hle

/-- The clock of a tail. -/
theorem tail_clock (hA : A.Simple) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : ∃ χ : ℝ → ℝ, StrictMonoOn χ (Icc u 1) ∧
    (∀ s ∈ Icc u 1, χ s ∈ Icc (0 : ℝ) 1 ∧ (A.part u 1).run (χ s) = A.run s ∧ (A.part u 1).part (χ s) 1 = A.part s 1) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc u 1, χ s = v) ∧ (A.part u 1).Simple := by
  have hd : 0 < 1 - u := by linarith [hu.2]
  set F : ℝ → Sph := fun r => A.run (u + (1 - u) * r) with hF
  have hin : ∀ r ∈ Icc (0 : ℝ) 1, u + (1 - u) * r ∈ Icc u 1 := fun r hr => ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hsub : Icc u 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hu.1
  have hFi : InjOn F (Icc 0 1) := fun r hr r' hr' e => by
    have := hA (hsub (hin r hr)) (hsub (hin r' hr')) e
    exact mul_left_cancel₀ hd.ne' (add_left_cancel this)
  obtain ⟨φ, hφ⟩ := exists_clocked (F := F) ((N17_2Window.continuous_run A).comp (by fun_prop)).continuousOn
  have hs : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e =>
    hab.ne' (hFi ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ e)⟩
  have hback : ∀ s ∈ Icc u 1, (s - u) / (1 - u) ∈ Icc (0 : ℝ) 1 := fun s hs' =>
    ⟨div_nonneg (by linarith [hs'.1]) hd.le, (div_le_one hd).2 (by linarith [hs'.2])⟩
  have hcan : ∀ s : ℝ, u + (1 - u) * ((s - u) / (1 - u)) = s := fun s => by rw [mul_div_cancel₀ _ hd.ne']; ring
  refine ⟨fun s => φ ((s - u) / (1 - u)), fun s h1 s' h1' h2 => hs (hback s h1) (hback s' h1') (div_lt_div_of_pos_right (by linarith) hd),
    fun s h1 => ⟨hφ.maps (hback s h1), ?_, ?_⟩, fun v hv => ?_, hφ.simple hFi⟩
  · have := hφ.run _ (hback s h1)
    simp only [hF, hcan] at this; exact this
  · rcases h1.2.lt_or_eq with h2 | h2
    · obtain ⟨-, h3⟩ := part_ofFun hφ hs (τ := (s - u) / (1 - u)) ⟨(hback s h1).1, (div_lt_one hd).2 (by linarith)⟩
      refine h3.trans ?_
      show Curve.ofFun _ = Curve.ofFun _
      congr 1; funext r
      simp only [hF]; congr 1
      field_simp; ring
    · subst h2
      have h3 := hφ.run 1 ⟨zero_le_one, le_rfl⟩
      show (A.part u 1).part (φ ((1 - u) / (1 - u))) 1 = _
      rw [div_self hd.ne', hφ.one]
      rw [hφ.one] at h3
      show Curve.ofFun (fun r => (Curve.ofFun F).run (1 + (1 - 1) * r)) = Curve.ofFun fun r => A.run (1 + (1 - 1) * r)
      congr 1; funext r
      rw [sub_self, zero_mul, add_zero, h3]; simp [hF]
  · obtain ⟨r, hr, e⟩ := hφ.surj hv
    refine ⟨_, hin r hr, ?_⟩
    show φ ((u + (1 - u) * r - u) / (1 - u)) = v
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne', e]

theorem Along.to_tail (hA : A.Simple) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (h : Along A f S)
    (hS : ∀ t ∈ S, ∀ v ∈ Icc (0 : ℝ) 1, A.run v = f t → u ≤ v) : Along (A.part u 1) f S := by
  obtain ⟨χ, h1, h2, -, h4⟩ := tail_clock hA hu
  obtain ⟨τ, hτ, hm⟩ := h.time
  have hτ1 : ∀ t ∈ S, τ t ∈ Icc u 1 := fun t ht => ⟨hS t ht _ (hτ t ht).1 (hτ t ht).2, (hτ t ht).1.2⟩
  exact along_of h4 (τ := χ ∘ τ) (fun t ht => ⟨(h2 _ (hτ1 t ht)).1, (h2 _ (hτ1 t ht)).2.1.trans (hτ t ht).2⟩)
    fun t ht t' ht' htt => h1 (hτ1 t ht) (hτ1 t' ht') (hm ht ht' htt)

theorem Along.of_tail (hA : A.Simple) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (h : Along (A.part u 1) f S) : Along A f S := by
  obtain ⟨χ, h1, h2, h3, -⟩ := tail_clock hA hu
  obtain ⟨τ, hτ, hm⟩ := h.time
  choose! ρ hρ hρχ using h3
  refine along_of hA (τ := ρ ∘ τ) (fun t ht => ?_) fun t ht t' ht' htt => ?_
  · have h5 := hρ _ (hτ t ht).1
    refine ⟨⟨hu.1.trans h5.1, h5.2⟩, ?_⟩
    show A.run (ρ (τ t)) = _
    rw [← (h2 _ h5).2.1, hρχ _ (hτ t ht).1]; exact (hτ t ht).2
  · have h5 := hρ _ (hτ t ht).1
    have h5' := hρ _ (hτ t' ht').1
    refine (h1.lt_iff_lt h5 h5').1 ?_
    rw [hρχ _ (hτ t ht).1, hρχ _ (hτ t' ht').1]; exact hm ht ht' htt

end IGBlueprint.Lib.N60_3Fin
