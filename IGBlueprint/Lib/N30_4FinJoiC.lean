import IGBlueprint.Lib.N30_4FinJoiB
import IGBlueprint.Lib.N30_3FinRi
import IGBlueprint.Lib.N30_3FinGeo

/-!
# Node 30.4, `OneMoreJoin`: one ray and a closed set

`Sn U z g t`: what the ray `g` from `z` has seen at the time `t`. It grows with `t`, it is continuous
from both sides (`sn_left`, `sn_right`). `exists_family`: countably many windows, one of which lies between any
continuum and any closed set off it. `sup_cases`: the ray is stopped at the exits of all windows off the
closed set `O` and at the time `c`; then it ends at the time `c`, or it has met `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2Cpl IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv
  IGBlueprint.Lib.N30_3FinTd

/-- What the ray has seen at the time `t`. -/
def Sn (U : Window) (z : ℂ) (g : Ray) (t : ℝ) : Set ℂ := (RayCut.cut t).pointsSeen U z g

variable {p : Seed} {U : Window} {z : ℂ} {g : Ray} {s t c : ℝ}

theorem sn_level (h : Rg p (around U z) g) {K : ℕ} (ht : t ≤ Ray.endTime (around U z) g K) :
    Sn U z g t = (· + z) '' (g K).trace t := by
  have h1 : Sn U z g t = (· + z) '' (g (clockLevel (around U z) g t)).trace t := front_eq h t
  have h2 : clockLevel (around U z) g t ≤ K := Nat.sInf_le ht
  rw [h1, (SamePast.absolute (g (clockLevel (around U z) g t)) t).trace le_rfl, h.level_absolute h2
    (Rg.clock_le ⟨K, ht⟩), ← (SamePast.absolute (g K) t).trace le_rfl]

theorem live_le (ht : Ray.live (around U z) g t) (hst : s ≤ t) : Ray.live (around U z) g s := live_mono ht hst

theorem sn_mono (h : Rg p (around U z) g) (ht : Ray.live (around U z) g t) (hst : s ≤ t) : Sn U z g s ⊆ Sn U z g t := by
  obtain ⟨K, hK⟩ := ht
  rw [sn_level h hK, sn_level h (hst.trans hK)]
  exact image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 hst)))

theorem sn_geo (h : Rg p (around U z) g) (t : ℝ) : IsCompact (Sn U z g t) ∧ IsConnected (Sn U z g t) ∧ z ∈ Sn U z g t :=
  have h1 := N30_3Fin.cut_seen h t
  ⟨h1.1, h1.2.1, h1.2.2.1⟩

theorem sn_sub (h : Rg p (around U z) g) (hz : z ∈ points U) (ht : Ray.live (around U z) g t) : Sn U z g t ⊆ points U :=
  seen_sub h hz ht

/-- Continuity from the left. -/
theorem sn_left (h : Rg p (around U z) g) (ht : Ray.live (around U z) g t) {A : Set ℂ}
    (hA : ∀ s < t, Sn U z g s ⊆ A) : Sn U z g t ⊆ closure A := by
  obtain ⟨K, hK⟩ := ht
  have h1 : ∀ s < t, (· + z) '' (g K).trace s ⊆ A := fun s hs => by
    rw [← sn_level h (hs.le.trans hK)]; exact hA s hs
  rw [sn_level h hK]
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with rfl | ⟨u, hu, rfl⟩
  · exact subset_closure (h1 (t - 1) (by linarith) ⟨0, mem_insert _ _, rfl⟩)
  · have hc : ContinuousWithinAt (fun u => (g K).η u + z) (Iio u) u :=
      ((h.adm K).continuous_η.add continuous_const).continuousWithinAt
    have h2 : u ∈ closure (Iio u) := by rw [closure_Iio]; exact self_mem_Iic
    refine closure_mono ?_ (hc.mem_closure_image h2)
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v < t := lt_of_lt_of_le hv hu
    exact h1 v hv' ⟨_, mem_insert_of_mem _ ⟨v, self_mem_Iic, rfl⟩, rfl⟩

/-- Continuity from the right. -/
theorem sn_right (h : Rg p (around U z) g) (hc : Ray.live (around U z) g c) (htc : t < c) {O : Set ℂ} (hO : IsClosed O)
    (hd : Disjoint (Sn U z g t) O) : ∃ s, t < s ∧ s ≤ c ∧ Disjoint (Sn U z g s) O := by
  obtain ⟨K, hK⟩ := hc
  rw [sn_level h (htc.le.trans hK)] at hd
  have hcn : Continuous fun u => (g K).η u + z := (h.adm K).continuous_η.add continuous_const
  have h1 : ∀ᶠ u in 𝓝 t, (g K).η u + z ∈ Oᶜ := hcn.continuousAt.eventually (hO.isOpen_compl.mem_nhds
    (disjoint_left.1 hd ⟨_, mem_insert_of_mem _ ⟨t, self_mem_Iic, rfl⟩, rfl⟩))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min c (t + ε / 2), lt_min htc (by linarith), min_le_left _ _, ?_⟩
  rw [sn_level h ((min_le_left _ _).trans hK), disjoint_left]
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with rfl | ⟨u, hu, rfl⟩
  · exact disjoint_left.1 hd ⟨0, mem_insert _ _, rfl⟩
  · by_cases hut : u ≤ t
    · exact disjoint_left.1 hd ⟨_, mem_insert_of_mem _ ⟨u, hut, rfl⟩, rfl⟩
    · refine h2 ?_
      have h3 : u ≤ t + ε / 2 := (mem_Iic.1 hu).trans (min_le_right _ _)
      rw [Real.dist_eq, abs_of_pos (by linarith [not_le.1 hut])]
      linarith

/-! ### Countably many windows -/

instance : Countable Bs := (TopologicalSpace.countable_countableBasis ℂ).to_subtype

/-- **Countably many exit windows** which separate the continua through the seeds from the closed sets. -/
theorem exists_family {n : ℕ} (U : Window) (z : Fin n → ℂ) (hz : ∀ i, z i ∈ points U) :
    ∃ W : ℕ → Fin n → Window, (∀ k i, exitWindow (W k i) (around U (z i))) ∧
      ∀ (i : Fin n) (K O : Set ℂ), IsCompact K → IsConnected K → (0 : ℂ) ∈ K → K ⊆ points (around U (z i)) →
        IsClosed O → Disjoint K O → ∃ k, K ⊆ points (W k i) ∧ Disjoint (closure (points (W k i))) O := by
  have h0 : ∀ i, (0 : ℂ) ∈ points (around U (z i)) := fun i => mem_around.2 (by rw [zero_add]; exact hz i)
  have hd : ∀ i, ∃ W₀, exitWindow W₀ (around U (z i)) := fun i => by
    obtain ⟨W, hW⟩ := exists_wins (z := 0) (h0 i)
    exact ⟨W 0, hW.zero 0, hW.conn 0, hW.cpt 0, fun w hw => by simpa using hW.sub 0 w hw⟩
  choose W₀ hW₀ using hd
  let C : Finset Bs → Window := fun p => ⟨connectedComponentIn (fu p) 0, (isOpen_fu p).connectedComponentIn⟩
  let F : Finset Bs → Fin n → Window := fun p i => if exitWindow (C p) (around U (z i)) then C p else W₀ i
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset Bs)
  refine ⟨fun k i => F (e k) i, fun k i => ?_, fun i K O hK hKc hK0 hKV hO hKO => ?_⟩
  · show exitWindow (if _ then _ else _) _
    split_ifs with h
    · exact h
    · exact hW₀ i
  · obtain ⟨G, hG, hKG, hGV, hGc⟩ := exists_open_between_and_isCompact_closure hK
      ((around U (z i)).isOpen.inter hO.isOpen_compl) fun w hw => ⟨hKV hw, disjoint_left.1 hKO hw⟩
    obtain ⟨q, hq1, hq2⟩ := exists_fu hK hG hKG
    obtain ⟨k, rfl⟩ := he q
    have h1 : points (C (e k)) ⊆ G := (connectedComponentIn_subset _ _).trans hq2
    have h2 : closure (points (C (e k))) ⊆ closure G := closure_mono h1
    have h3 : exitWindow (C (e k)) (around U (z i)) := ⟨mem_connectedComponentIn (hq1 hK0),
      isConnected_connectedComponentIn_iff.2 (hq1 hK0), hGc.of_isClosed_subset isClosed_closure h2,
      fun w hw => (hGV (h2 hw)).1⟩
    refine ⟨k, ?_, ?_⟩ <;> show _ <;> simp only [F, ite_eq_left h3]
    · exact hKc.isPreconnected.subset_connectedComponentIn hK0 hq1
    · exact disjoint_left.2 fun w hw => (hGV (h2 hw)).2

/-! ### The supremum of the exits -/

/-- The supremum of the time `b` and the cuts `A q`. -/
def bs (b : ℝ) (A : ℕ → RayCut) : ℝ := sSup (insert b {t | ∃ q, A q = .cut t})

variable {b : ℝ} {A : ℕ → RayCut}

theorem bs_bdd (hbc : b ≤ c) (hA : ∀ q, Bef (A q) c) : BddAbove (insert b {t | ∃ q, A q = .cut t}) := by
  refine ⟨c, ?_⟩
  rintro _ (rfl | ⟨q, hq⟩)
  · exact hbc
  · have := hA q
    rw [hq] at this
    exact this.resolve_left (by simp)

theorem bs_le (hbc : b ≤ c) (hA : ∀ q, Bef (A q) c) (hf : ∀ q, A q ≠ .full) (t : ℝ) :
    bs b A ≤ t ↔ b ≤ t ∧ ∀ q, Bef (A q) t := by
  unfold bs
  rw [csSup_le_iff (bs_bdd hbc hA) (insert_nonempty _ _)]
  constructor
  · refine fun h => ⟨h b (mem_insert _ _), fun q => ?_⟩
    rcases cut_cases (hf q) with h1 | ⟨s, h1⟩
    · exact Or.inl h1
    · rw [h1]; exact Or.inr (h s (mem_insert_of_mem _ ⟨q, h1⟩))
  · rintro ⟨h1, h2⟩ _ (rfl | ⟨q, hq⟩)
    · exact h1
    · have := h2 q
      rw [hq] at this
      exact this.resolve_left (by simp)

/-- **At the supremum the ray has reached the time `c` or the closed set `O`**, and it is in the closure of what was seen before. -/
theorem sup_cases (h : Rg p (around U z) g) (hc : Ray.live (around U z) g c) (hbc : b ≤ c) (hA : ∀ q, Bef (A q) c)
    (hf : ∀ q, A q ≠ .full) {O : Set ℂ} (hO : IsClosed O)
    (hW : ∀ s ≤ c, Disjoint (Sn U z g s) O → ∃ q, A q ≠ .seed ∧ s ≤ tcv (A q)) :
    (bs b A = c ∨ ¬ Disjoint (Sn U z g (bs b A)) O) ∧
      Sn U z g (bs b A) ⊆ closure (Sn U z g b ∪ ⋃ q, ⋃ (_ : A q ≠ .seed), Sn U z g (tcv (A q))) := by
  have hle : bs b A ≤ c := (bs_le hbc hA hf c).2 ⟨hbc, hA⟩
  have hub : ∀ q, A q ≠ .seed → tcv (A q) ≤ bs b A := fun q hq =>
    (((bs_le hbc hA hf _).1 le_rfl).2 q).resolve_left hq
  constructor
  · by_contra hne
    rw [not_or, not_not] at hne
    obtain ⟨s, h1, h2, h3⟩ := sn_right h hc (lt_of_le_of_ne hle hne.1) hO hne.2
    obtain ⟨q, h4, h5⟩ := hW s h2 h3
    exact absurd (h5.trans (hub q h4)) (not_le.2 h1)
  · refine sn_left h (live_le hc hle) fun s hs => ?_
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) hs
    rcases ht with rfl | ⟨q, hq⟩
    · exact (sn_mono h (live_le hc hbc) hst.le).trans subset_union_left
    · have h4 : A q ≠ .seed := by rw [hq]; simp
      have h5 : tcv (A q) = t := by rw [hq]; rfl
      refine (sn_mono h (live_le hc ((hub q h4).trans hle)) (h5 ▸ hst.le)).trans (Subset.trans ?_ subset_union_right)
      exact subset_iUnion₂ (s := fun q (_ : A q ≠ .seed) => Sn U z g (tcv (A q))) q h4

end IGBlueprint.Lib.N30_4FinJoi
