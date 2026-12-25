import MoT.S15B51F
import MoT.S13GK

/-!
# The sectors of a fan contain all components (complement to item 1.3)

A fan of `n` rays from `0` to `∞` in the half-plane has `n + 1` sectors. The pieces of the sectors are all components of the complement of the `n`
rays, and each component is a piece of exactly one sector. For one ray this is `S13C1.comp_side`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.S12E1 MoT.S13C1 MoT.S13S1
open IGBlueprint.Lib.N5_3Fin (Good)

/-- The rays of a fan in order from left to right: simple chords, each in the closed components of the others on the correct side. -/
structure Fan {n : ℕ} (c : Fin n → Curve) : Prop where
  good : ∀ j, Good (c j)
  right : ∀ i j, i < j → Pasted (c i) (c j) .right
  left : ∀ i j, i < j → Pasted (c j) (c i) .left

/-- Almost every fan of flow lines is of this kind. -/
theorem ae_fan {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i) : ∀ᵐ c ∂fanLaw γ v, Fan c := by
  have := S13F.prob_fan hγ (∑ i, v i)
  have hx := S13F.pos_mem hv
  have hF : Measurable fun (h : HField) (j : Fin n) => S13F.ray γ (∑ i, v i) (S13F.pos v j) h :=
    measurable_pi_iff.2 fun j => S13F.measurable_ray hγ (hx j)
  have h1 : ∀ᵐ c ∂fanLaw γ v, ∀ i j, i < j → Pasted (c j) (c i) .left := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i < j
    swap
    · exact ae_of_all _ fun _ h => (hij h).elim
    rw [S13F.fanLaw_eq, S13F.raysLaw]
    have hm := (((measurable_pi_apply j).prodMk (measurable_pi_apply i)) (N5_3.measurable_ordinary_pasted .left) :
      MeasurableSet {c : Fin n → Curve | (c j, c i) ∈ _})
    have h := (ae_map_iff hF.aemeasurable hm).2
      (S13F.ae_ordinary hγ (hx j) hx .left i (S13F.pos_strictMono hv hij))
    exact h.mono fun c hc _ => hc.2.2
  filter_upwards [S13C1.fan_good hγ v hv, h1] with c h2 h3
  exact ⟨h2.1, h2.2, h3⟩

variable {c y : Curve} {s : Side} {P Q : Piece}

/-- A piece on one side of a ray does not meet a ray on the other side. -/
theorem host_off (hc : Good c) (hP : Host c s P) (hy : Pasted c y s.opp) : Disjoint P.U y.trace := by
  obtain ⟨q, hq, hs, hU, -⟩ := piece_pocket_times hc hP
  refine disjoint_left.2 fun z hz h => ?_
  have h1 : z ∈ c.trace := wrong_side hc hy hq (hs ▸ (opp_ne s).symm) h (subset_closure (hU ▸ hz))
  rw [← hU] at hz
  exact (N6_6Region.dom_in hq hz).2 h1

/-- No region lies on both sides of a ray. -/
theorem not_both (hc : Good c) {U : Region} (hU : U.Nonempty) (hP : Host c .left P) (hQ : Host c .right Q) (h1 : U ⊆ P.U) (h2 : U ⊆ Q.U) :
    False := by
  obtain ⟨z, hz⟩ := hU
  obtain ⟨a, ha, ea⟩ := hP.1
  obtain ⟨b, hb, eb⟩ := hQ.1
  rw [half_walls] at ha ea eb
  have e : Q.U = P.U := by
    rw [ea, eb]
    exact (connectedComponentIn_eq (eb ▸ h2 hz)).trans (connectedComponentIn_eq (ea ▸ h1 hz)).symm
  have := (comp_side hc ⟨a, ha, ea⟩).unique ⟨P, hP, rfl⟩ ⟨Q, hQ, e⟩
  cases this

/-- **Two rays.** A component of the complement of both, in a component of `c` on the side of `y`, is a piece between the two or a piece beyond `y`. -/
theorem comp_two (hc : Good c) (hy : Pasted c y s) (hy' : Pasted y c s.opp) {A : Side → Curve} (h1 : A s = y) (h2 : A s.opp = c)
    {U : Region} (hU : IsComp (half \ (c.trace ∪ y.trace)) U) (hP : Host c s P) (hUP : U ⊆ P.U) :
    (∃ p, IsPiece half A p ∧ p.U = U) ∨ ∃ p, Host y s p ∧ p.U = U := by
  obtain ⟨z, hz, rfl⟩ := hU
  have hzU := mem_connectedComponentIn hz
  have hF := hP.on_ray.1.1
  have him : P.F '' half = P.U := hF.1.2.2.1.image_eq
  obtain ⟨w, hw, hwz⟩ : z ∈ P.F '' half := him ▸ hUP hzU
  have hb := MoT.S13G.branch_good hc hy hP
  have hwb : w ∉ (Sk13.Piece.branch P y).trace := fun h => by
    have h3 : P.F w ∈ P.F '' (Sk13.Piece.branch P y).trace := mem_image_of_mem _ h
    rw [(hP.arc_branch hc hy).img] at h3
    obtain ⟨t, ht, e⟩ := h3
    exact hz.2 (Or.inr (hwz ▸ e ▸ N9_8.run_mem_trace y t))
  have hwV := mem_connectedComponentIn (show w ∈ half \ (Sk13.Piece.branch P y).trace from ⟨hw, hwb⟩)
  obtain ⟨σ, ⟨p', hp', e'⟩, -⟩ := comp_side hb ⟨w, ⟨hw, hwb⟩, rfl⟩
  -- a piece which contains `z`, lies in `P` and has `y` as a wall is the component of `z`
  have key : ∀ {B : Side → Curve} {p : Piece}, IsPiece half B p → p.U = P.F '' p'.U → (∃ σ, B σ = y) →
      half \ (c.trace ∪ y.trace) ⊆ half \ ((B .left).trace ∪ (B .right).trace) →
        p.U = connectedComponentIn (half \ (c.trace ∪ y.trace)) z := fun {B p} hp e ⟨σ, hσ⟩ hsub => by
    have hzp : z ∈ p.U := by rw [e, e', ← hwz]; exact mem_image_of_mem _ hwV
    have hpP : p.U ⊆ P.U := by rw [e, ← him]; exact image_mono (piece_sub hp')
    refine Subset.antisymm ((piece_region hp).2.isPreconnected.subset_connectedComponentIn hzp fun x hx => ⟨piece_sub hp hx, ?_⟩) ?_
    · rintro (h | h)
      · have := piece_off hP s.opp
        rw [wall_in] at this
        exact disjoint_left.1 this (hpP hx) h
      · exact disjoint_left.1 (hσ ▸ piece_off hp σ) hx h
    · obtain ⟨a, -, ea⟩ := hp.1
      rw [ea] at hzp ⊢
      rw [connectedComponentIn_eq hzp]
      exact connectedComponentIn_mono _ hsub
  have hw' : ∀ (B : Side → Curve) (s : Side), ((B .left).trace ∪ (B .right).trace) = (B s).trace ∪ (B s.opp).trace := fun B s => by
    cases s
    · rfl
    · exact union_comm _ _
  rcases S13S1.side_cases s.opp σ with rfl | rfl
  · left
    obtain ⟨p, hp, e⟩ := (nested_near (A := A) (A' := fun P => walls (sideOf s.opp) fun _ : Fin 1 => Sk13.Piece.branch P y) hc hy h1 h2
      (fun P => by cases s <;> exact wall_in _ _) fun P => wall_out _ _).up P p' hP hp'
    exact ⟨p, hp, key hp e ⟨s, h1⟩ (by rw [hw' A s, h1, h2, union_comm])⟩
  · right
    have hs : s.opp.opp = s := by cases s <;> rfl
    rw [hs] at hp'
    obtain ⟨p, hp, e⟩ := (nested_far (A := walls (sideOf s) fun _ : Fin 1 => y) (A' := fun P => walls (sideOf s) fun _ : Fin 1 => Sk13.Piece.branch P y)
      hc hy hy' (wall_out _ _) (wall_in _ _) (fun P => wall_out _ _) fun P => wall_in _ _).up P p' hP hp'
    refine ⟨p, hp, key hp e ⟨s.opp, wall_in _ _⟩ ?_⟩
    rw [half_walls]
    exact sdiff_subset_sdiff_right subset_union_right

/-! ## The walls of a sector -/

variable {n : ℕ} {f : Fin n → Curve}

theorem walls_left {i : Fin (n + 1)} (h : 0 < i.1) : walls i f .left = f ⟨i.1 - 1, by omega⟩ := by simp [walls, Side.select, h]
theorem walls_right {i : Fin (n + 1)} (h : i.1 < n) : walls i f .right = f ⟨i.1, h⟩ := by simp [walls, Side.select, h]
theorem walls_left' {i : Fin (n + 1)} (h : ¬ 0 < i.1) : walls i f .left = rayCurve .left := by simp only [walls, Side.select, dite_eq_right h]; simp
theorem walls_right' {i : Fin (n + 1)} (h : ¬ i.1 < n) : walls i f .right = rayCurve .right := by simp only [walls, Side.select, dite_eq_right h]; simp

theorem walls_first {i : Fin (n + 1)} (h0 : ¬ 0 < i.1) (h : i.1 < n) : walls i f = walls (sideOf .left) fun _ : Fin 1 => f ⟨i.1, h⟩ := by
  funext s; cases s
  · rw [walls_left' h0, wall_out]
  · rw [walls_right h]; exact (wall_in .left _).symm

theorem walls_last {i : Fin (n + 1)} (h0 : 0 < i.1) (h : ¬ i.1 < n) : walls i f = walls (sideOf .right) fun _ : Fin 1 => f ⟨i.1 - 1, by omega⟩ := by
  funext s; cases s
  · rw [walls_left h0]; exact (wall_in .right _).symm
  · rw [walls_right' h, wall_out]

/-- A piece of the sector `i` is on the right of the ray before it. -/
theorem piece_right (hf : Fan f) {i : Fin (n + 1)} {p : Piece} (hp : IsPiece half (walls i f) p) (h0 : 0 < i.1) :
    ∃ P, Host (f ⟨i.1 - 1, by omega⟩) .right P ∧ p.U ⊆ P.U := by
  by_cases h : i.1 < n
  · refine inside (hf.good _) (hf.right _ ⟨i.1, h⟩ (Fin.lt_def.2 (by show i.1 - 1 < i.1; omega))) (piece_region hp) (piece_sub hp)
      (by have := piece_off hp .left; rwa [walls_left h0] at this) fun z hz => ?_
    have := frontier_piece hp hz
    rw [walls_left h0, walls_right h] at this
    exact this.elim Or.inl fun h => Or.inr (Or.inl h)
  · exact ⟨p, by rw [walls_last h0 h] at hp; exact hp, Subset.rfl⟩

/-- A piece of the sector `i` is on the left of the ray after it. -/
theorem piece_left (hf : Fan f) {i : Fin (n + 1)} {p : Piece} (hp : IsPiece half (walls i f) p) (h : i.1 < n) :
    ∃ P, Host (f ⟨i.1, h⟩) .left P ∧ p.U ⊆ P.U := by
  by_cases h0 : 0 < i.1
  · refine inside (hf.good _) (hf.left ⟨i.1 - 1, by omega⟩ _ (Fin.lt_def.2 (by show i.1 - 1 < i.1; omega))) (piece_region hp) (piece_sub hp)
      (by have := piece_off hp .right; rwa [walls_right h] at this) fun z hz => ?_
    have := frontier_piece hp hz
    rw [walls_left h0, walls_right h] at this
    exact this.elim (fun h => Or.inr (Or.inl h)) Or.inl
  · exact ⟨p, by rw [walls_first h0 h] at hp; exact hp, Subset.rfl⟩

/-- A piece of a sector meets none of the rays. -/
theorem piece_free (hf : Fan f) {i : Fin (n + 1)} {p : Piece} (hp : IsPiece half (walls i f) p) (j : Fin n) : Disjoint p.U (f j).trace := by
  by_cases h : j.1 < i.1
  · have h0 : 0 < i.1 := by omega
    by_cases hj : j.1 = i.1 - 1
    · have := piece_off hp .left
      rwa [walls_left h0, show (⟨i.1 - 1, by omega⟩ : Fin n) = j from Fin.ext hj.symm] at this
    · obtain ⟨P, hP, hs⟩ := piece_right hf hp h0
      exact (host_off (hf.good _) hP (hf.left j _ (Fin.lt_def.2 (by show j.1 < i.1 - 1; omega)))).mono_left hs
  · have h0 : i.1 < n := by omega
    by_cases hj : j.1 = i.1
    · have := piece_off hp .right
      rwa [walls_right h0, show (⟨i.1, h0⟩ : Fin n) = j from Fin.ext hj.symm] at this
    · obtain ⟨P, hP, hs⟩ := piece_left hf hp h0
      exact (host_off (hf.good _) hP (hf.right _ j (Fin.lt_def.2 (by show i.1 < j.1; omega)))).mono_left hs

theorem ray_free (s : Side) : Disjoint half (rayCurve s).trace := by
  refine disjoint_left.2 ?_
  rintro z hz ⟨v, hv, rfl⟩
  exact S12G.shore_not_half (ray_mem_shore s hv) hz

theorem wall_cases (i : Fin (n + 1)) (s : Side) : (∃ j, walls i f s = f j) ∨ walls i f s = rayCurve s := by
  cases s
  · by_cases h : 0 < i.1
    exacts [Or.inl ⟨_, walls_left h⟩, Or.inr (walls_left' h)]
  · by_cases h : i.1 < n
    exacts [Or.inl ⟨_, walls_right h⟩, Or.inr (walls_right' h)]

/-- So it is a component of the complement of all rays. -/
theorem piece_comp (hf : Fan f) {i : Fin (n + 1)} {p : Piece} (hp : IsPiece half (walls i f) p) {z : Sph} (hz : z ∈ p.U) :
    p.U = connectedComponentIn (half \ ⋃ j, (f j).trace) z := by
  refine Subset.antisymm ((piece_region hp).2.isPreconnected.subset_connectedComponentIn hz fun x hx => ⟨piece_sub hp hx, ?_⟩) ?_
  · rintro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (piece_free hf hp j) hx hj
  · obtain ⟨a, -, ea⟩ := hp.1
    rw [ea] at hz ⊢
    rw [connectedComponentIn_eq hz]
    refine connectedComponentIn_mono _ fun x hx => ⟨hx.1, ?_⟩
    have : ∀ s, x ∉ (walls i f s).trace := fun s h => by
      rcases wall_cases (f := f) i s with ⟨j, e⟩ | e
      · exact hx.2 (mem_iUnion.2 ⟨j, e ▸ h⟩)
      · exact disjoint_left.1 (ray_free s) hx.1 (e ▸ h)
    rintro (h | h)
    exacts [this _ h, this _ h]

theorem piece_lt (hf : Fan f) {i i' : Fin (n + 1)} {p p' : Piece} (hp : IsPiece half (walls i f) p) (hp' : IsPiece half (walls i' f) p')
    (e : p.U = p'.U) (h : i.1 < i'.1) : False := by
  obtain ⟨L, hL, h1⟩ := piece_left hf hp (by omega)
  obtain ⟨R, hR, h2⟩ := piece_right hf hp' (by omega)
  have hne := (piece_region hp).2.nonempty
  by_cases hk : i.1 = i'.1 - 1
  · have e1 : (⟨i.1, by omega⟩ : Fin n) = ⟨i'.1 - 1, by omega⟩ := Fin.ext hk
    rw [e1] at hL
    exact not_both (hf.good _) hne hL hR h1 (e ▸ h2)
  · have hlt : (⟨i.1, by omega⟩ : Fin n) < ⟨i'.1 - 1, by omega⟩ := Fin.lt_def.2 (by show i.1 < i'.1 - 1; omega)
    obtain ⟨L', hL', h3⟩ := inside (hf.good _) (hf.left _ _ hlt) (piece_region hL) (piece_sub hL)
      (host_off (hf.good _) hL (hf.right _ _ hlt)) fun z hz => by
        have := frontier_piece hL hz
        rw [wall_out .left, show walls (sideOf .left) (fun _ : Fin 1 => f ⟨i.1, by omega⟩) .right = _ from wall_in .left _] at this
        exact this.elim (fun h => Or.inr (Or.inr h)) fun h => Or.inr (Or.inl h)
    exact not_both (hf.good _) hne hL' hR (h1.trans h3) (e ▸ h2)

/-- **All components, each in one sector.** -/
theorem comp_sector (hf : Fan f) {U : Region} (hU : IsComp (half \ ⋃ j, (f j).trace) U) :
    ∃! i : Fin (n + 1), ∃ p, IsPiece half (walls i f) p ∧ p.U = U := by
  obtain ⟨z, hz, rfl⟩ := hU
  have hz' : ∀ j, z ∈ half \ (f j).trace := fun j => ⟨hz.1, fun h => hz.2 (mem_iUnion.2 ⟨j, h⟩)⟩
  -- the point `z` is on one side of each ray
  have hS : ∀ j, ∃ s, ∃ P, Host (f j) s P ∧ z ∈ P.U := fun j => by
    obtain ⟨s, ⟨P, hP, e⟩, -⟩ := comp_side (hf.good j) ⟨z, hz' j, rfl⟩
    exact ⟨s, P, hP, e ▸ mem_connectedComponentIn (hz' j)⟩
  suffices H : ∃ i : Fin (n + 1), ∃ p, IsPiece half (walls i f) p ∧ z ∈ p.U by
    obtain ⟨i, p, hp, hzp⟩ := H
    refine ⟨i, ⟨p, hp, piece_comp hf hp hzp⟩, ?_⟩
    rintro i' ⟨p', hp', e'⟩
    have e := (piece_comp hf hp hzp).trans e'.symm
    rcases lt_trichotomy i'.1 i.1 with h | h | h
    exacts [(piece_lt hf hp' hp e.symm h).elim, Fin.ext h, (piece_lt hf hp hp' e h).elim]
  obtain ⟨m, hm, h1, h2⟩ : ∃ m, ∃ _ : m ≤ n, (∀ h : m < n, ∃ P, Host (f ⟨m, h⟩) .left P ∧ z ∈ P.U) ∧
      ∀ h : 0 < m, ∃ P, Host (f ⟨m - 1, by omega⟩) .right P ∧ z ∈ P.U := by
    have hex : ∃ k, ∀ h : k < n, ∃ P, Host (f ⟨k, h⟩) .left P ∧ z ∈ P.U := ⟨n, fun h => (lt_irrefl _ h).elim⟩
    have hm : Nat.find hex ≤ n := Nat.find_min' hex fun h => (lt_irrefl _ h).elim
    refine ⟨Nat.find hex, hm, Nat.find_spec hex, fun h => ?_⟩
    have h4 : Nat.find hex - 1 < Nat.find hex := by omega
    have h3 := Nat.find_min hex h4
    obtain ⟨s, hs⟩ := hS ⟨Nat.find hex - 1, h4.trans_le hm⟩
    cases s
    · exact (h3 fun _ => hs).elim
    · exact hs
  refine ⟨⟨m, by omega⟩, ?_⟩
  by_cases h0 : 0 < m <;> by_cases h : m < n
  · obtain ⟨P, hP, hzP⟩ := h2 h0
    obtain ⟨L, hL, hzL⟩ := h1 h
    have hlt : (⟨m - 1, by omega⟩ : Fin n) < ⟨m, h⟩ := Fin.lt_def.2 (by show m - 1 < m; omega)
    have hz2 : z ∈ half \ ((f ⟨m - 1, by omega⟩).trace ∪ (f ⟨m, h⟩).trace) := ⟨hz.1, fun h => h.elim (hz' _).2 (hz' _).2⟩
    have hsub : connectedComponentIn (half \ ((f ⟨m - 1, by omega⟩).trace ∪ (f ⟨m, h⟩).trace)) z ⊆ P.U := by
      obtain ⟨a, -, ea⟩ := hP.1
      rw [half_walls] at ea
      rw [ea] at hzP ⊢
      rw [connectedComponentIn_eq hzP]
      exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)
    rcases comp_two (A := walls ⟨m, by omega⟩ f) (hf.good _) (hf.right _ _ hlt) (hf.left _ _ hlt) (walls_right h) (walls_left h0) ⟨z, hz2, rfl⟩ hP hsub
      with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
    · exact ⟨q, hq, e ▸ mem_connectedComponentIn hz2⟩
    · exact (not_both (hf.good _) (singleton_nonempty z) hL hq (singleton_subset_iff.2 hzL)
        (singleton_subset_iff.2 (e ▸ mem_connectedComponentIn hz2))).elim
  · obtain ⟨P, hP, hzP⟩ := h2 h0
    exact ⟨P, by rw [walls_last (i := ⟨m, by omega⟩) h0 h]; exact hP, hzP⟩
  · obtain ⟨P, hP, hzP⟩ := h1 h
    exact ⟨P, by rw [walls_first (i := ⟨m, by omega⟩) h0 h]; exact hP, hzP⟩
  · obtain rfl : n = 0 := by omega
    obtain ⟨q, hq, e, -⟩ := MoT.S15B51.whole_piece f
    exact ⟨q, by obtain rfl : m = 0 := by omega
                 exact hq, e ▸ hz.1⟩

/-- **The lists of the sectors contain all components, each once.** -/
theorem lists_all {γ : ℝ} {r : RawChain (Dec hWin n)} {d : Fin (n + 1) → CutData} (hd : ∀ i, (d i).Of γ half (walls i) r) {i : ℕ} {l : ℝ} {h : HField}
    (hi : r i = some (l, h, f)) (hf : Fan f) {U : Region} (hU : IsComp (half \ ⋃ j, (f j).trace) U) :
    ∃! q : Fin (n + 1) × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U := by
  obtain ⟨k, ⟨p, hp, e⟩, hk⟩ := comp_sector hf hU
  obtain ⟨m, h1, h2, h3⟩ := (hd k).2.2.1 i l h f hi p hp
  refine ⟨(k, m), ⟨h1, h2, h3.trans e⟩, ?_⟩
  rintro ⟨k', m'⟩ ⟨g1, g2, g3⟩
  dsimp only at g1 g2 g3
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 g1
  obtain ⟨l'', h'', c'', a1, a2, -⟩ := (hd k').1 m' l' g hg
  rw [g2, hi] at a1
  obtain ⟨rfl, rfl, rfl⟩ : l = l'' ∧ h = h'' ∧ f = c'' := by simpa using a1
  obtain rfl : k' = k := hk k' ⟨_, a2, g3⟩
  exact congrArg (Prod.mk k') ((hd k').2.1 m' m g1 h1 (g2.trans h2.symm) (g3.trans (h3.trans e).symm))

end MoT.Full
