import IGBlueprint.Lib.Stm37_1
import IGBlueprint.Lib.N37_1FinIso
import IGBlueprint.S37TwoData

/-!
# Node 37.1: the frozen statement from the separate steps

`local_escape`: if the source returns to a small disc infinitely often, it makes any number of disjoint passages before some live time.
Up to this time it is a plane conic ray, and each passage crosses one of finitely many walls in a compact set (`PassStep`). The number
of these crossings is bounded (`CountStep`), which is a contradiction. `n37_1_of_steps`: with `EscapeStep` this gives the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N25_6Fin (posAt Alive around_zero)
open IGBlueprint.Lib.N32_1Fin (World rays pth)

/-- A finite union of sets with uniform bounds has a uniform bound. -/
theorem union_bound {ι : Type} {J : ι → Prop} {Z : Set ℂ} (hZ : Z.Finite) {C : ℂ → ι → Set (ℝ × ℝ)}
    (h : ∀ v ∈ Z, ∃ M : ℕ, ∀ j, J j → (C v j).encard ≤ (M : ℕ∞)) :
    ∃ M : ℕ, ∀ j, J j → (⋃ v ∈ Z, C v j).encard ≤ (M : ℕ∞) := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact ⟨0, fun j _ => by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨M, hM⟩ := ih fun v hv => h v (mem_insert_of_mem _ hv)
    obtain ⟨M', hM'⟩ := h a (mem_insert _ _)
    refine ⟨M' + M, fun j hj => ?_⟩
    rw [biUnion_insert]
    refine (encard_union_le _ _).trans ?_
    push_cast
    exact add_le_add (hM' j hj) (hM j hj)

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {φ₁ φ₂ : ℝ}
  {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray} {U : Window} {h : Fld U} {γ : Ray}

/-- **The source leaves a neighborhood of every point except its seed.** -/
theorem local_escape (hpass : PassStep) (hret : ReturnStep) (hcount : CountStep) (hp : p.good) (g₁ : Generic p φ₁)
    (g₂ : Generic p φ₂) (hUc : IsConnected (points U)) (h0U : (0 : ℂ) ∈ points U)
    (hN : Near p Φ 0 (Src hk hG F φ₁ φ₂ Φ S) h γ) (hrg : Rg p (around U 0) γ) (hfi : Fine (around U 0) γ)
    (hw : ∀ L : Lab, L.ok U → ∃ g, Wal hk hG F φ₁ φ₂ g ∧ Fits p.q p h L g) {o : ℂ} (ho : o ∈ points U) (ho0 : o ≠ 0) :
    ∃ r > 0, ∃ i, ∀ t ∈ Alive (around U 0) γ, Ray.endTime (around U 0) γ i < t → posAt (around U 0) γ t ∉ ball o r := by
  -- the disc and its walls
  obtain ⟨L, hL, hoL⟩ : ∃ L : Lab, L.ok U ∧ o ∈ points L.win := by
    obtain ⟨q, ρ, hρ, h1, h2, h3⟩ := exists_ratball4 U.isOpen ho ho0
    have hρ2 : (0 : ℝ) < ((ρ / 2 : ℚ) : ℝ) := by push_cast; linarith
    refine ⟨⟨q, ρ / 2, 0⟩, ⟨hρ2, fun z hz => ?_⟩, ?_⟩
    · have hz' : z ∈ ball (ratC q) ρ := closedBall_subset_ball (by push_cast; linarith) hz
      exact ⟨h1 (ball_subset_closedBall hz'), fun h => h2 (h ▸ hz')⟩
    · rw [Lab.points_win]
      exact ball_subset_ball (by push_cast; linarith) h3
  obtain ⟨g, hg, hf⟩ := hw L hL
  obtain ⟨c, T, hfull⟩ := hg.full
  obtain ⟨R, hR, hRL⟩ := Metric.isOpen_iff.1 L.win.isOpen o hoL
  set r := R / 3 with hr
  have hr0 : 0 < r := by positivity
  have hRr : 3 * r = R := by rw [hr]; ring
  obtain ⟨Z, hZ, hZf, hcross⟩ := hpass p.q (rays F φ₁ g) (rays F φ₂ g) (dyadicSeeds ⊤) hg.world subset_rfl c T hfull o (3 * r)
    r hr0
  refine ⟨r, hr0, ?_⟩
  by_contra hcon
  push Not at hcon
  have hKL : closedBall o (2 * r) ⊆ points L.win := (closedBall_subset_ball (by linarith)).trans hRL
  -- the bounds for the crossings
  let J : PlaneField → Prop := fun H => ∃ N : Window, Src hk hG F φ₁ φ₂ Φ S H ∧ L.win ≤ N ∧ N ≤ U ∧
    fieldCongr p.r (restrictField N h) (restrictField N H)
  let C₁ : ℂ → PlaneField → Set (ℝ × ℝ) := fun v H =>
    {q : ℝ × ℝ | XP (pos (con Φ 0 H) 0) (ln F φ₁ v g) q.1 q.2 ∧ ln F φ₁ v g q.2 ∈ closedBall o (2 * r)}
  let C₂ : ℂ → PlaneField → Set (ℝ × ℝ) := fun v H =>
    {q : ℝ × ℝ | XP (pos (con Φ 0 H) 0) (ln F φ₂ v g) q.1 q.2 ∧ ln F φ₂ v g q.2 ∈ closedBall o (2 * r)}
  choose! M₁ hM₁ using fun v (hv : v ∈ dyadicSeeds ⊤) =>
    hcount p hk hG F φ₁ Φ S hp g₁ U h L g hL hg.fst hf v hv _ hKL (isCompact_closedBall _ _)
  choose! M₂ hM₂ using fun v (hv : v ∈ dyadicSeeds ⊤) =>
    hcount p hk hG F φ₂ Φ S hp g₂ U h L g hL hg.snd hf v hv _ hKL (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := union_bound (J := J) hZf (C := fun v H => C₁ v H ∪ C₂ v H) fun v hv => ⟨M₁ v + M₂ v, fun H ⟨N, a1, a2, a3, a4⟩ => by
    refine (encard_union_le _ _).trans ?_
    push_cast
    exact add_le_add (hM₁ v (hZ hv) H N a1.fst a2 a3 a4).2 (hM₂ v (hZ hv) H N a1.snd a2 a3 a4).2⟩
  -- many passages
  have hKU : closedBall o (2 * r) ⊆ points (around U 0) := by rw [around_zero]; exact hKL.trans hL.le
  obtain ⟨a, b, hab⟩ := hret (posAt (around U 0) γ) (Ray.endTime (around U 0) γ) o r hr0 (mono_end hfi) (cont_live hrg hfi)
    (exits_leave hrg hfi (isCompact_closedBall _ _) hKU) fun i => by
      obtain ⟨t, h1, h2, h3⟩ := hcon i; exact ⟨t, h1, h2, h3⟩
  have hsep : ∀ i j, i < j → b i < a j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact (hab i).2.1
    | succ j _ ih => exact ih.trans ((hab j).1.trans (hab j).2.1)
  have hbmono : ∀ i j, i ≤ j → b i ≤ b j := fun i j hij => by
    rcases hij.lt_or_eq with h1 | rfl
    · exact ((hsep i j h1).trans (hab j).1).le
    · exact le_rfl
  -- a connected compact set with the disc and the source
  have hpc : IsPathConnected (points U) := (U.isOpen.isConnected_iff_isPathConnected).1 hUc
  obtain ⟨ζ, hζ⟩ := hpc.joinedIn 0 h0U o ho
  have hD : points L.win ⊆ closedBall (ratC L.q) L.ρ := by rw [Lab.points_win]; exact ball_subset_closedBall
  set K : Set ℂ := range ζ ∪ closedBall (ratC L.q) L.ρ with hK
  obtain ⟨w, H, hKw, hwU, hH, hcg, T₀, T₀', htT, e, he⟩ := near_iso' (fun H hH => (hH.fst 0).nice) hN hrg hfi (K := K)
    ((isCompact_range ζ.continuous).union (isCompact_closedBall _ _))
    ⟨⟨0, Or.inl ⟨0, ζ.source⟩⟩, IsPreconnected.union o ⟨1, ζ.target⟩ (hD hoL) (isPreconnected_range ζ.continuous)
      (convex_closedBall _ _).isPreconnected⟩
    (union_subset (by rintro _ ⟨r, rfl⟩; exact hζ r) (hL.2.trans sdiff_subset)) (Or.inl ⟨0, ζ.source⟩)
    (t := b M) (hab M).2.2.1
  have hLw : L.win ≤ cw w := fun z hz => hKw (Or.inr (hD hz))
  have hwU' : cw w ≤ U := subset_closure.trans hwU.2
  set y := pos (con Φ 0 H) 0 with hy
  have hridge : Ridge y 0 := (hH.fst 0).nice.ridge 0
  have hbT : ∀ i ≤ M, b i ≤ T₀ := fun i hi => (hbmono i M hi).trans htT.le
  have hball : ball o (3 * r) ⊆ points L.win := by rw [hRr]; exact hRL
  -- each passage crosses a wall
  have hone : ∀ i ≤ M, ∃ q : ℝ × ℝ, q ∈ (⋃ v ∈ Z, C₁ v H ∪ C₂ v H) ∧ ∃ t : Iic T₀, (e t : ℝ) = q.1 ∧ (t : ℝ) ∈ Icc (a i) (b i) := by
    intro i hi
    obtain ⟨h1, -, -, h2, h3⟩ := hab i
    let A : Iic T₀ := ⟨a i, h1.le.trans (hbT i hi)⟩
    let B : Iic T₀ := ⟨b i, hbT i hi⟩
    have hAB : (e A : ℝ) < e B := e.lt_iff_lt.2 (show A < B from h1)
    have hback : ∀ t ∈ Icc (e A : ℝ) (e B), ∃ s : Iic T₀, (e s : ℝ) = t ∧ (s : ℝ) ∈ Icc (a i) (b i) := fun t ht => by
      obtain ⟨s, hs⟩ := e.surjective ⟨t, ht.2.trans (e B).2⟩
      have hs' : (e s : ℝ) = t := congrArg Subtype.val hs
      refine ⟨s, hs', ?_, ?_⟩
      · exact (e.le_iff_le.1 (show (e A : ℝ) ≤ e s by rw [hs']; exact ht.1) : A ≤ s)
      · exact (e.le_iff_le.1 (show (e s : ℝ) ≤ e B by rw [hs']; exact ht.2) : s ≤ B)
    have him : ∀ t ∈ Icc (e A : ℝ) (e B), y t ∈ closedBall o (2 * r) := fun t ht => by
      obtain ⟨s, hs, hs'⟩ := hback t ht
      rw [← hs, he s]; exact h2 ⟨s, hs', rfl⟩
    obtain ⟨v, hv, t, ht, s, hs⟩ := hcross y hridge.cont hridge.arc (fun v hv t => hH.off v (hZ hv) t)
      (fun v hv => ⟨fun s t h4 h5 => (hM₁ v (hZ hv) H _ hH.fst hLw hwU' hcg).1 s t h4 (hball h5),
        fun s t h4 h5 => (hM₂ v (hZ hv) H _ hH.snd hLw hwU' hcg).1 s t h4 (hball h5)⟩) (e A) (e B) hAB
      (by rintro _ ⟨t, ht, rfl⟩; exact closedBall_subset_ball (by linarith) (him t ht)) (by rw [he A, he B]; exact h3)
    obtain ⟨t', ht', ht''⟩ := hback t ht
    refine ⟨(t, s), mem_iUnion₂.2 ⟨v, hv, ?_⟩, t', ht', ht''⟩
    rcases hs with hs | hs
    · exact Or.inl ⟨hs, by have := him t ht; rwa [hs.1] at this⟩
    · exact Or.inr ⟨hs, by have := him t ht; rwa [hs.1] at this⟩
  choose f hf1 hf2 using fun i : Fin (M + 1) => hone i (Nat.lt_succ_iff.1 i.2)
  have hinj : Function.Injective f := by
    have key : ∀ i j : Fin (M + 1), i < j → f i ≠ f j := fun i j hij heq => by
      obtain ⟨t, h1, h2⟩ := hf2 i
      obtain ⟨t', h1', h2'⟩ := hf2 j
      rw [← heq, ← h1] at h1'
      have h3 : t' = t := e.injective (Subtype.ext h1')
      rw [h3] at h2'
      linarith [hsep i j hij, h2.2, h2'.1]
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact key i j h1 hij
    · exact key j i h1 hij.symm
  have hle := (encard_le_encard (range_subset_iff.2 hf1)).trans (hM H ⟨cw w, hH, hLw, hwU', hcg⟩)
  rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
  exact absurd (by exact_mod_cast hle : M + 1 ≤ M) (by omega)

/-- **The frozen statement from the steps.** No other node is a hypothesis. -/
theorem n37_1_of_steps (hpass : PassStep) (hret : ReturnStep) (hesc : EscapeStep) (hcount : CountStep) (hgood : GoodStep) :
    IGBlueprint.Lib.Stm.n37_1 := by
  intro p U m hk hp hu
  obtain ⟨hG, F, φ₁, φ₂, Φ, S, g₁, g₂, hae⟩ := hgood p U m hp hk hu
  filter_upwards [hae] with x ⟨hN, hrg, hfi, hw⟩
  intro K hKU hK
  obtain ⟨i, hi⟩ := hesc (posAt (around U 0) x.1) (Ray.endTime (around U 0) x.1) (points U) U.isOpen hu.2.2.1 (mono_end hfi)
    (cont_live hrg hfi) (fun K hK hKc => exits_leave hrg hfi hKc (by rw [around_zero]; exact hK))
    (fun o ho ho0 => local_escape hpass hret hcount hp g₁ g₂ hu.2.1 hu.2.2.1 hN hrg hfi hw ho ho0) K hKU hK
  refine ⟨i, fun t ht hit hmem => hi t ht hit ?_⟩
  have h1 : Ray.atPoint U 0 x.1 t = posAt (around U 0) x.1 t := add_zero _
  rwa [h1] at hmem

end IGBlueprint.Lib.N37_1Fin
