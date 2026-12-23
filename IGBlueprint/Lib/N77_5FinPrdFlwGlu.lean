import IGBlueprint.Lib.N77_5FinPrdFlwClk
import IGBlueprint.Lib.N77_1FinLin

/-!
# 77.5, the law given the first path: two pieces with equal parts are equal

`glue_pieces`: two pieces of lifts, cut at two dense families of parameter intervals in the same order. If corresponding parts are the
same curve, the two pieces are the same curve. The families are indexed by lenses, and `idx` tells them apart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N77_1Fin.Lin (idx)

local notation "𝕀" => unitInterval

variable {b b' : Passage} {Y Y' : Curve} {c₀ c₁ d₀ d₁ : ℝ}

/-- The clock of a piece in the parameter of the lift. -/
theorem pclock (h : b.lifts Y) (h0 : 0 ≤ c₀) (h01 : c₀ < c₁) (h1 : c₁ ≤ 1) : ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc c₀ c₁) ∧
    StrictMonoOn φ (Icc c₀ c₁) ∧ MapsTo φ (Icc c₀ c₁) 𝕀 ∧ (∀ x ∈ 𝕀, ∃ u ∈ Icc c₀ c₁, φ u = x) ∧
      ∀ u ∈ Icc c₀ c₁, (piece b c₀ c₁).run (φ u) = gg b u := by
  obtain ⟨E, E1, -, -, -, E5⟩ := wclock h h0 h01 h1
  have hd := sub_pos.2 h01
  have hm : ∀ u ∈ Icc c₀ c₁, (u - c₀) / (c₁ - c₀) ∈ 𝕀 := fun u hu =>
    ⟨div_nonneg (by linarith [hu.1]) hd.le, (div_le_one hd).2 (by linarith [hu.2])⟩
  have he : ∀ u (hu : u ∈ Icc c₀ c₁), projIcc 0 1 zero_le_one ((u - c₀) / (c₁ - c₀)) = ⟨_, hm u hu⟩ := fun u hu => projIcc_of_mem _ (hm u hu)
  refine ⟨fun u => E (projIcc 0 1 zero_le_one ((u - c₀) / (c₁ - c₀))), by fun_prop, fun u hu v hv huv => ?_, fun u _ => (E _).2, fun x hx => ?_,
    fun u hu => ?_⟩
  · dsimp only
    rw [he u hu, he v hv]
    exact E1 (Subtype.mk_lt_mk.2 (div_lt_div_of_pos_right (by linarith) hd))
  · let q : 𝕀 := E.symm ⟨x, hx⟩
    have hq : c₀ + (c₁ - c₀) * (q : ℝ) ∈ Icc c₀ c₁ := ⟨by nlinarith [q.2.1], by nlinarith [q.2.2]⟩
    refine ⟨_, hq, ?_⟩
    have : projIcc 0 1 zero_le_one ((c₀ + (c₁ - c₀) * (q : ℝ) - c₀) / (c₁ - c₀)) = q := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']; exact projIcc_val _ q
    dsimp only
    rw [this]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩)
  · dsimp only
    rw [he u hu, E5]
    congr 1
    show c₀ + (c₁ - c₀) * ((u - c₀) / (c₁ - c₀)) = u
    rw [mul_div_cancel₀ _ hd.ne']; ring

/-- A family of parameter intervals in a window: disjoint, and dense in a form which does not depend on the member with a given index. -/
structure Fam (K : Set Lens) (u v : Lens → ℝ) (c₀ c₁ : ℝ) : Prop where
  low : ∀ k ∈ K, c₀ ≤ u k
  lt : ∀ k ∈ K, u k < v k
  high : ∀ k ∈ K, v k ≤ c₁
  disj : ∀ i ∈ K, ∀ j ∈ K, idx i ≠ idx j → v i ≤ u j ∨ v j ≤ u i
  dense : ∀ x y, c₀ ≤ x → x < y → y ≤ c₁ → ∃ z ∈ Ioo x y, ∃ k₀ ∈ K, ∀ k ∈ K, idx k = idx k₀ → z ∈ Ioo (u k) (v k)

theorem Fam.data {K : Set Lens} {u v : Lens → ℝ} (F : Fam K u v c₀ c₁) {φ : ℝ → ℝ} (m : StrictMonoOn φ (Icc c₀ c₁))
    (mp : MapsTo φ (Icc c₀ c₁) 𝕀) (sj : ∀ x ∈ 𝕀, ∃ u ∈ Icc c₀ c₁, φ u = x) {r : ℕ → Lens} (hr : ∀ j ∈ idx '' K, r j ∈ K ∧ idx (r j) = j) :
    N17_2Glue.Data (idx '' K) (fun j => φ (u (r j))) fun j => φ (v (r j)) := by
  have I1 : ∀ k ∈ K, u k ∈ Icc c₀ c₁ := fun k hk => ⟨F.low k hk, (F.lt k hk).le.trans (F.high k hk)⟩
  have I2 : ∀ k ∈ K, v k ∈ Icc c₀ c₁ := fun k hk => ⟨(F.low k hk).trans (F.lt k hk).le, F.high k hk⟩
  refine ⟨fun j hj => ?_, fun i hi j hj hij => ?_, fun x y hx hxy hy => ?_⟩
  · have := (hr j hj).1
    exact ⟨(mp (I1 _ this)).1, m (I1 _ this) (I2 _ this) (F.lt _ this), (mp (I2 _ this)).2⟩
  · obtain ⟨h1, e1⟩ := hr i hi
    obtain ⟨h2, e2⟩ := hr j hj
    exact (F.disj _ h1 _ h2 (by rw [e1, e2]; exact hij)).imp (m.monotoneOn (I2 _ h1) (I1 _ h2)) (m.monotoneOn (I2 _ h2) (I1 _ h1))
  · obtain ⟨x', hx', rfl⟩ := sj x ⟨hx, hxy.le.trans hy⟩
    obtain ⟨y', hy', rfl⟩ := sj y ⟨hx.trans hxy.le, hy⟩
    obtain ⟨z, hz, k₀, hk₀, hk⟩ := F.dense x' y' hx'.1 ((m.lt_iff_lt hx' hy').1 hxy) hy'.2
    have hz' : z ∈ Icc c₀ c₁ := ⟨hx'.1.trans hz.1.le, hz.2.le.trans hy'.2⟩
    obtain ⟨h1, e1⟩ := hr (idx k₀) ⟨k₀, hk₀, rfl⟩
    have h2 := hk _ h1 e1
    exact ⟨idx k₀, ⟨k₀, hk₀, rfl⟩, φ z, ⟨m hx' hz' hz.1, m hz' hy' hz.2⟩, m (I1 _ h1) hz' h2.1, m hz' (I2 _ h1) h2.2⟩

/-- **Two pieces with equal parts are equal.** -/
theorem glue_pieces {K : Set Lens} {u v u' v' : Lens → ℝ} (h : b.lifts Y) (h' : b'.lifts Y') (h0 : 0 ≤ c₀) (h01 : c₀ < c₁) (h1 : c₁ ≤ 1)
    (k0 : 0 ≤ d₀) (k01 : d₀ < d₁) (k1 : d₁ ≤ 1) (F : Fam K u v c₀ c₁) (F' : Fam K u' v' d₀ d₁)
    (ord : ∀ i ∈ K, ∀ j ∈ K, idx i ≠ idx j → (v i ≤ u j ↔ v' i ≤ u' j))
    (eq : ∀ k ∈ K, piece b (u k) (v k) = piece b' (u' k) (v' k)) : piece b c₀ c₁ = piece b' d₀ d₁ := by
  obtain ⟨φ, c, m, mp, sj, e⟩ := pclock h h0 h01 h1
  obtain ⟨φ', c', m', mp', sj', e'⟩ := pclock h' k0 k01 k1
  have hr : ∀ j, ∃ k, j ∈ idx '' K → k ∈ K ∧ idx k = j := fun j => by
    by_cases hj : j ∈ idx '' K
    · obtain ⟨k, hk⟩ := hj; exact ⟨k, fun _ => hk⟩
    · exact ⟨default, fun h => absurd h hj⟩
  choose r hr using hr
  have I1 : ∀ k ∈ K, u k ∈ Icc c₀ c₁ := fun k hk => ⟨F.low k hk, (F.lt k hk).le.trans (F.high k hk)⟩
  have I2 : ∀ k ∈ K, v k ∈ Icc c₀ c₁ := fun k hk => ⟨(F.low k hk).trans (F.lt k hk).le, F.high k hk⟩
  have J1 : ∀ k ∈ K, u' k ∈ Icc d₀ d₁ := fun k hk => ⟨F'.low k hk, (F'.lt k hk).le.trans (F'.high k hk)⟩
  have J2 : ∀ k ∈ K, v' k ∈ Icc d₀ d₁ := fun k hk => ⟨(F'.low k hk).trans (F'.lt k hk).le, F'.high k hk⟩
  have key : (piece b c₀ c₁).fd (piece b' d₀ d₁) ≤ 0 := by
    refine N17_2Glue.fd_le_of_pieces (F.data m mp sj hr) (F'.data m' mp' sj' hr) (fun i hi j hj hij => ?_) fun j hj => ?_
    · obtain ⟨h1, e1⟩ := hr i hi
      obtain ⟨h2, e2⟩ := hr j hj
      rw [m.le_iff_le (I2 _ h1) (I1 _ h2), m'.le_iff_le (J2 _ h1) (J1 _ h2)]
      exact ord _ h1 _ h2 (by rw [e1, e2]; exact hij)
    · obtain ⟨hk, -⟩ := hr j hj
      have s1 : Icc (u (r j)) (v (r j)) ⊆ Icc c₀ c₁ := Icc_subset_Icc (F.low _ hk) (F.high _ hk)
      have s2 : Icc (u' (r j)) (v' (r j)) ⊆ Icc d₀ d₁ := Icc_subset_Icc (F'.low _ hk) (F'.high _ hk)
      rw [N47_2Fin.part_of (F.lt _ hk).le (c.mono s1) (m.monotoneOn.mono s1) fun t ht => e t (s1 ht),
        N47_2Fin.part_of (F'.lt _ hk).le (c'.mono s2) (m'.monotoneOn.mono s2) fun t ht => e' t (s2 ht)]
      have h3 : (Curve.ofFun fun s => gg b (u (r j) + (v (r j) - u (r j)) * s)) = Curve.ofFun fun s => gg b' (u' (r j) + (v' (r j) - u' (r j)) * s) :=
        eq _ hk
      rw [h3]
      exact (dist_self (α := Curve) _).le
  exact IGBlueprint.Lib.eq_of_fd_eq_zero (le_antisymm key (dist_nonneg (α := Curve)))

end IGBlueprint.Lib.N77_5FinPrd.Flw
