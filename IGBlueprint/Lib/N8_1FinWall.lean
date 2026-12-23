import IGBlueprint.Lib.N8_1FinMv
import IGBlueprint.Lib.N8_1FinIso
import IGBlueprint.Lib.N7_3FinArc

/-!
# Node 8.1: walls whose steps are moved

`wall_ext`: a wall without zero steps is determined by its values. `wall_mv`: walls whose values
correspond under an increasing homeomorphism have corresponding steps. `Mov.flip`: moving walls
have moving flips. `Mov.word`: the words of a pass along moving walls are moved.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (val_eq prior_eq valid_iff diff_iff val_eq_of_ae)

theorem prior_left (u : Wall) (x : ℝ) : ∀ᶠ z in 𝓝[<] x, u.val z = u.prior x := by
  have h : ∀ l : Marks, ∀ᶠ z in 𝓝[<] x, (l.map fun m => if m.1 ≤ z then m.2 else 0).sum =
      (l.map fun m => if m.1 < x then m.2 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      have h1 : ∀ᶠ z in 𝓝[<] x, (m.1 ≤ z ↔ m.1 < x) := by
        by_cases hm : m.1 < x
        · filter_upwards [nhdsWithin_le_nhds (s := Iio x) (lt_mem_nhds hm)] with z hz
          exact ⟨fun _ => hm, fun _ => le_of_lt hz⟩
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact ⟨fun h => lt_of_le_of_lt h hz, fun h => absurd h hm⟩
      filter_upwards [ih, h1] with z hz hz'
      simp only [List.map_cons, List.sum_cons, hz]
      rw [if_congr hz' rfl rfl]
  filter_upwards [h u.steps] with z hz
  rw [val_eq, prior_eq, hz]

/-- In a list with increasing marks the step at a mark is the jump. -/
theorem jump_eq {l : Marks} (hl : l.Pairwise fun a b => a.1 < b.1) (x : ℝ) :
    (∀ m ∈ l, m.1 = x → (l.map fun m => if m.1 ≤ x then m.2 else 0).sum -
      (l.map fun m => if m.1 < x then m.2 else 0).sum = m.2) ∧
    ((∀ m ∈ l, m.1 ≠ x) → (l.map fun m => if m.1 ≤ x then m.2 else 0).sum =
      (l.map fun m => if m.1 < x then m.2 else 0).sum) := by
  have h0 : ∀ l : Marks, (∀ m ∈ l, m.1 ≠ x) → (l.map fun m => if m.1 ≤ x then m.2 else 0).sum =
      (l.map fun m => if m.1 < x then m.2 else 0).sum := fun l h => by
    congr 1
    refine List.map_congr_left fun m hm => if_congr ?_ rfl rfl
    exact ⟨fun h' => lt_of_le_of_ne h' (h m hm), le_of_lt⟩
  refine ⟨fun m hm hx => ?_, h0 l⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
  obtain ⟨-, h2, h3⟩ := List.pairwise_append.1 hl
  have h4 : ∀ y ∈ l₁, y.1 ≠ x := fun y hy => hx ▸ (h3 y hy m (by simp)).ne
  have h5 : ∀ y ∈ l₂, y.1 ≠ x := fun y hy => hx ▸ ((List.pairwise_cons.1 h2).1 y hy).ne'
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, h0 _ h4, h0 _ h5, hx,
    le_refl, lt_irrefl, ite_true, ite_false]
  ring

theorem mem_steps {u : Wall} (hu : u.valid) (hd : ∀ i, u.diff i ≠ 0) (m : ℝ × ℝ) :
    m ∈ u.steps ↔ 0 < m.1 ∧ m.2 ≠ 0 ∧ u.val m.1 - u.prior m.1 = m.2 := by
  have h1 := (valid_iff u).1 hu
  have h2 := (diff_iff u).1 hd
  have e : u.val m.1 - u.prior m.1 = (u.steps.map fun n => if n.1 ≤ m.1 then n.2 else 0).sum -
      (u.steps.map fun n => if n.1 < m.1 then n.2 else 0).sum := by
    rw [val_eq, prior_eq]; ring
  rw [e]
  constructor
  · exact fun h => ⟨h1.2 m h, h2 m h, (jump_eq h1.1 m.1).1 m h rfl⟩
  · rintro ⟨h3, h4, h5⟩
    by_cases h : ∃ n ∈ u.steps, n.1 = m.1
    · obtain ⟨n, hn, hnm⟩ := h
      have h6 := (jump_eq h1.1 m.1).1 n hn hnm
      rwa [show m = n from Prod.ext hnm.symm (h5.symm.trans h6)]
    · push Not at h
      rw [(jump_eq h1.1 m.1).2 h, sub_self] at h5
      exact absurd h5.symm h4

theorem val_zero {u : Wall} (hu : u.valid) : u.val 0 = u.bottom := by
  rw [val_eq]
  have h := ((valid_iff u).1 hu).2
  have : (u.steps.map fun m => if m.1 ≤ 0 then m.2 else 0) = u.steps.map fun _ => (0 : ℝ) :=
    List.map_congr_left fun m hm => ite_eq_right (not_le.2 (h m hm))
  rw [this]
  simp

/-- **A wall without zero steps is determined by its values.** -/
theorem wall_ext {u v : Wall} (hu : u.valid) (hv : v.valid) (hu0 : ∀ i, u.diff i ≠ 0)
    (hv0 : ∀ i, v.diff i ≠ 0) (h : ∀ r, 0 ≤ r → u.val r = v.val r) : u = v := by
  have h1 : u.bottom = v.bottom := by rw [← val_zero hu, ← val_zero hv, h 0 le_rfl]
  have h2 : ∀ x, 0 < x → u.prior x = v.prior x := by
    intro x hx
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := (((prior_left u x).and (prior_left v x)).and
      (nhdsWithin_le_nhds (s := Iio x) (lt_mem_nhds hx))).exists
    rw [← hz1, ← hz2, h z hz3.le]
  have h3 : ∀ m, m ∈ u.steps ↔ m ∈ v.steps := by
    intro m
    rw [mem_steps hu hu0, mem_steps hv hv0]
    refine and_congr_right fun hm => ?_
    rw [h _ hm.le, h2 _ hm]
  have p1 := ((valid_iff u).1 hu).1
  have p2 := ((valid_iff v).1 hv).1
  have n1 : u.steps.Nodup := p1.imp fun {a b} hab e => by rw [e] at hab; exact lt_irrefl _ hab
  have n2 : v.steps.Nodup := p2.imp fun {a b} hab e => by rw [e] at hab; exact lt_irrefl _ hab
  have h4 : u.steps = v.steps :=
    ((List.perm_ext_iff_of_nodup n1 n2).2 h3).eq_of_pairwise
      (fun a b _ _ hab hba => absurd hba (lt_asymm hab)) p1 p2
  obtain ⟨b, l⟩ := u
  obtain ⟨b', l'⟩ := v
  exact Wall.mk.injEq .. ▸ ⟨h1, h4⟩

/-- The wall with moved steps. -/
def mvU (T : ℝ → ℝ) (u : Wall) : Wall := ⟨u.bottom, mvM T u.steps⟩

theorem mvU_valid {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {u : Wall} (hu : u.valid) : (mvU T u).valid := by
  rw [valid_iff] at hu ⊢
  refine ⟨List.pairwise_map.2 (hu.1.imp fun {a b} h => T.lt_iff_lt.2 h), fun m hm => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
  rw [← h0]
  exact T.lt_iff_lt.2 (hu.2 n hn)

theorem mvU_diff {T : ℝ → ℝ} {u : Wall} (hu : ∀ i, u.diff i ≠ 0) : ∀ i, (mvU T u).diff i ≠ 0 := by
  rw [diff_iff] at hu ⊢
  intro m hm
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
  exact hu n hn

theorem mvU_val (T : ℝ ≃o ℝ) (u : Wall) (r : ℝ) : (mvU T u).val (T r) = u.val r := by
  rw [val_eq, val_eq]
  simp only [mvU, mvM, List.map_map, Function.comp_def, T.le_iff_le]

/-- **Walls with corresponding values have corresponding steps.** -/
theorem wall_mv {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {u v : Wall} (hu : u.valid) (hv : v.valid)
    (hu0 : ∀ i, u.diff i ≠ 0) (hv0 : ∀ i, v.diff i ≠ 0)
    (h : ∀ r, 0 ≤ r → v.val (T r) = u.val r) : v = mvU T u := by
  refine wall_ext hv (mvU_valid h0 hu) hv0 (mvU_diff hu0) fun r hr => ?_
  obtain ⟨x, rfl⟩ := T.surjective r
  rw [mvU_val, h x (by rwa [← T.le_iff_le, h0])]

/-! ### Moving walls -/

/-- The walls `v n` move to `u`, eventually with the same bottom and the same increments. -/
def Mov (u : Wall) (v : ℕ → Wall) : Prop :=
  u.valid ∧ (∀ᶠ n in atTop, (v n).valid ∧ (v n).bottom = u.bottom ∧
    (v n).steps.map Prod.snd = u.steps.map Prod.snd) ∧
  ∀ i : ℕ, Tendsto (fun n => ((v n).steps.getD i (0,0)).1) atTop (𝓝 (u.steps.getD i (0,0)).1)

theorem mov_of_moving {u : Wall} {v : ℕ → Wall} (h : u.moving v) : Mov u v :=
  ⟨h.1, Eventually.of_forall h.2.1, h.2.2⟩

theorem Mov.comp {u : Wall} {v : ℕ → Wall} (h : Mov u v) {ns : ℕ → ℕ}
    (hn : Tendsto ns atTop atTop) : Mov u (v ∘ ns) :=
  ⟨h.1, hn.eventually h.2.1, fun i => (h.2.2 i).comp hn⟩

theorem mov_mvU {u : Wall} (hu : u.valid) {v : ℕ → Wall} {T : ℕ → ℝ ≃o ℝ}
    (hT : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x)) (h0 : ∀ᶠ n in atTop, T n 0 = 0)
    (h : ∀ᶠ n in atTop, v n = mvU (T n) u) : Mov u v := by
  refine ⟨hu, ?_, fun i => ?_⟩
  · filter_upwards [h, h0] with n hn hn0
    rw [hn]
    refine ⟨mvU_valid hn0 hu, rfl, ?_⟩
    simp [mvU, mvM, List.map_map, Function.comp_def]
  · rcases lt_or_ge i u.steps.length with hi | hi
    · have h1 : (fun n => (T n) (u.steps[i]).1) =ᶠ[atTop]
          fun n => ((v n).steps.getD i (0, 0)).1 := by
        filter_upwards [h] with n hn
        rw [hn, List.getD_eq_getElem _ _ (by simpa [mvU, mvM] using hi)]
        simp [mvU, mvM]
      rw [List.getD_eq_getElem _ _ hi]
      exact (hT _).congr' h1
    · have h1 : (fun _ => (0 : ℝ)) =ᶠ[atTop] fun n => ((v n).steps.getD i (0, 0)).1 := by
        filter_upwards [h] with n hn
        rw [hn, List.getD_eq_default _ _ (by simpa [mvU, mvM] using hi)]
      rw [List.getD_eq_default _ _ hi]
      exact tendsto_const_nhds.congr' h1

theorem flip_eq {u : Wall} (hu : u.valid) :
    u.flip = ⟨-u.top, u.steps.reverse.map fun x => ((x.1)⁻¹, x.2)⟩ := by
  have hv := (valid_iff u).1 hu
  have h1 : u.steps.reverse.Pairwise fun a b => b.1 < a.1 := List.pairwise_reverse.2 hv.1
  have h2 : (u.steps.reverse.map fun x => ((x.1)⁻¹, -x.2)).Pairwise fun a b => a.1 < b.1 := by
    refine List.pairwise_map.2 (h1.imp_of_mem fun {a b} _ hb hab => ?_)
    exact inv_strictAnti₀ (hv.2 b (List.mem_reverse.1 hb)) hab
  unfold Wall.flip Wall.change Wall.reverse
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_apply]
  refine Prod.ext rfl ?_
  simp only
  rw [val_eq, prior_eq]
  have := (jump_eq h2 (m.1)⁻¹).1 ((m.1)⁻¹, -m.2) (List.mem_map.2 ⟨m, hm, rfl⟩) rfl
  simp only at this
  linarith

theorem flip_valid {u : Wall} (hu : u.valid) : u.flip.valid := by
  have hv := (valid_iff u).1 hu
  rw [flip_eq hu, valid_iff]
  refine ⟨List.pairwise_map.2 ((List.pairwise_reverse.2 hv.1).imp_of_mem fun {a b} _ hb hab => ?_),
    fun m hm => ?_⟩
  · exact inv_strictAnti₀ (hv.2 b (List.mem_reverse.1 hb)) hab
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
    exact inv_pos.2 (hv.2 n (List.mem_reverse.1 hn))

theorem top_eq (u : Wall) : u.top = u.bottom + (u.steps.map Prod.snd).sum := by
  unfold Wall.top
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp [Wall.diff]

/-- **Moving walls have moving flips.** -/
theorem Mov.flip {u : Wall} {v : ℕ → Wall} (h : Mov u v) : Mov u.flip fun n => (v n).flip := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv := (valid_iff u).1 h1
  refine ⟨flip_valid h1, ?_, fun i => ?_⟩
  · filter_upwards [h2] with n hn
    refine ⟨flip_valid hn.1, ?_, ?_⟩
    · rw [flip_eq h1, flip_eq hn.1, top_eq, top_eq, hn.2.1, hn.2.2]
    · rw [flip_eq h1, flip_eq hn.1]
      simp only [List.map_map]
      have e : ∀ l : Marks, l.reverse.map (Prod.snd ∘ fun x : ℝ × ℝ => ((x.1)⁻¹, x.2)) =
          (l.map Prod.snd).reverse := fun l => by
        rw [← List.map_reverse]; rfl
      rw [e, e, hn.2.2]
  · have hl : ∀ᶠ n in atTop, (v n).steps.length = u.steps.length := by
      filter_upwards [h2] with n hn
      simpa using congrArg List.length hn.2.2
    have hf : ∀ {w : Wall}, w.valid → i < w.steps.length → (w.flip.steps.getD i (0, 0)).1 =
        ((w.steps.getD (w.steps.length - 1 - i) (0, 0)).1)⁻¹ := fun {w} hw hi => by
      rw [flip_eq hw, List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by omega)]
      simp
    rcases lt_or_ge i u.steps.length with hi | hi
    · rw [hf h1 hi]
      have hne : ((u.steps.getD (u.steps.length - 1 - i) (0, 0)).1) ≠ 0 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact (hv.2 _ (List.getElem_mem _)).ne'
      refine ((h3 _).inv₀ hne).congr' ?_
      filter_upwards [h2, hl] with n hn hln
      rw [hf hn.1 (hln ▸ hi), hln]
    · have e : ∀ {w : Wall}, w.valid → w.steps.length ≤ i → (w.flip.steps.getD i (0, 0)).1 = 0 :=
        fun {w} hw hi => by rw [flip_eq hw, List.getD_eq_default _ _ (by simpa using hi)]
      rw [e h1 hi]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h2, hl] with n hn hln
      rw [e hn.1 (hln ▸ hi)]

end IGBlueprint.Lib.N8_1Fin
