import IGBlueprint.Lib.N31_1FinDefs

/-!
# Node 31.1, pieces N4b and N4c: chains of joined dyadic points

* `Joined.symm`, `Joined.widen`, `Joined.trans`: the relation composes, and the sets add up.
* `finite_mesh`: a disc contains finitely many points of one level.
* `exists_hub`: under `HubAt` all late points of a disc are joined, in small discs, to points of one fixed level.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

section joined
variable {x y v : ℝ → ℂ} {S T : Set ℂ} {z : ℂ}

theorem Joined.symm (h : Joined x y S) : Joined y x S := by
  obtain ⟨s, t, h, h1, h2⟩ := h
  exact ⟨t, s, h.symm, h2, h1⟩

theorem Joined.widen (h : Joined x y S) (hST : S ⊆ T) : Joined x y T := by
  obtain ⟨s, t, h, h1, h2⟩ := h
  exact ⟨s, t, h, fun r hr => hST (h1 r hr), fun r hr => hST (h2 r hr)⟩

/-- A match can be started later, and the skipped part of the second path is a part of the first. -/
theorem mat_later_mem {s t : ℝ} (h : Mat x y s t) {s' : ℝ} (hs : s ≤ s') (hx : ∀ r ≤ s', x r ∈ S)
    (hy : ∀ r ≤ t, y r ∈ T) : ∃ t', Mat x y s' t' ∧ ∀ r ≤ t', y r ∈ S ∪ T := by
  obtain ⟨e, he⟩ := h
  let a : Ici s := ⟨s', hs⟩
  have hq : ∀ q : Ici ((e a : Ici t) : ℝ), (q : ℝ) ∈ Ici t := fun q =>
    mem_Ici.2 (le_trans (mem_Ici.1 (e a).2) (mem_Ici.1 q.2))
  let f : Ici s' ≃o Ici ((e a : Ici t) : ℝ) :=
    { toFun := fun r => ⟨e ⟨r, hs.trans r.2⟩, e.monotone (show a ≤ ⟨r, _⟩ from r.2)⟩
      invFun := fun q => ⟨e.symm ⟨q, hq q⟩, by
        have h1 : e a ≤ e (e.symm ⟨q, hq q⟩) := by
          rw [e.apply_symm_apply]; exact q.2
        exact e.le_iff_le.1 h1⟩
      left_inv := fun r => by simp
      right_inv := fun q => by
        have h2 : ((e (e.symm ⟨(q : ℝ), hq q⟩) : Ici t) : ℝ) = q :=
          congrArg Subtype.val (e.apply_symm_apply ⟨(q : ℝ), hq q⟩)
        exact Subtype.ext h2
      map_rel_iff' := fun {p q} => by
        show e ⟨p, _⟩ ≤ e ⟨q, _⟩ ↔ _
        rw [e.le_iff_le]; rfl }
  refine ⟨_, ⟨f, fun r => he ⟨r, hs.trans r.2⟩⟩, fun r hr => ?_⟩
  rcases le_total r t with h1 | h1
  · exact Or.inr (hy r h1)
  have h2 : e.symm ⟨r, h1⟩ ≤ a := by
    rw [e.symm_apply_le]; exact hr
  have h3 := he (e.symm ⟨r, h1⟩)
  rw [e.apply_symm_apply] at h3
  exact Or.inl ((show y r = _ from h3) ▸ hx _ h2)

theorem Joined.trans (h : Joined x y S) (h' : Joined y v T) : Joined x v (S ∪ T) := by
  obtain ⟨s, t, h, h1, h2⟩ := h
  obtain ⟨t', u, h', h3, h4⟩ := h'
  rcases le_total t' t with hle | hle
  · obtain ⟨u', h5, h6⟩ := mat_later_mem h' hle h2 h4
    exact ⟨s, u', h.trans h5, fun r hr => Or.inl (h1 r hr), h6⟩
  · obtain ⟨s', h5, h6⟩ := mat_later_mem h.symm hle h3 h1
    exact ⟨s', u, h5.symm.trans h', fun r hr => (h6 r hr).symm, fun r hr => Or.inr (h4 r hr)⟩

theorem joined_self (hx : Tendsto x atBot (𝓝 z)) (hS : S ∈ 𝓝 z) : Joined x x S := by
  obtain ⟨M, hM⟩ := eventually_atBot.1 (hx.eventually_mem hS)
  exact ⟨M, M, Mat.refl x M, hM, hM⟩

theorem Joined.start_mem (h : Joined x y S) (hS : IsClosed S) (hx : Tendsto x atBot (𝓝 z)) : z ∈ S := by
  obtain ⟨s, t, -, h1, -⟩ := h
  exact hS.mem_of_tendsto hx ((eventually_le_atBot s).mono h1)

end joined

/-! ### The dyadic points -/

theorem mesh_mono {l m : ℕ} (h : l ≤ m) : mesh l ⊆ mesh m := by
  rintro z ⟨a, b, rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨a * 2 ^ d, b * 2 ^ d, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

theorem finite_mesh (l : ℕ) (R : ℝ) : (mesh l ∩ closedBall 0 R).Finite := by
  have h2 : (0 : ℝ) < 2 ^ l := by positivity
  have hf : (Icc (-⌈2 ^ l * R⌉) ⌈2 ^ l * R⌉ ×ˢ Icc (-⌈2 ^ l * R⌉) ⌈2 ^ l * R⌉ : Set (ℤ × ℤ)).Finite :=
    (finite_Icc _ _).prod (finite_Icc _ _)
  refine (hf.image fun p : ℤ × ℤ => ((p.1 : ℂ) + p.2 * Complex.I) / 2 ^ l).subset ?_
  rintro z ⟨⟨a, b, hz⟩, hR⟩
  have hw : ((a : ℂ) + b * Complex.I) = 2 ^ l * z := by
    rw [hz]; field_simp
  have hn : ‖(a : ℂ) + b * Complex.I‖ ≤ 2 ^ l * R := by
    rw [hw, norm_mul, norm_pow, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hR) h2.le
  have key : ∀ c : ℤ, |(c : ℝ)| ≤ 2 ^ l * R → c ∈ Icc (-⌈2 ^ l * R⌉) ⌈2 ^ l * R⌉ := fun c hc => by
    have h3 := abs_le.1 (hc.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
  refine ⟨(a, b), ⟨key a ?_, key b ?_⟩, hz.symm⟩
  · have := (Complex.abs_re_le_norm _).trans hn
    simpa using this
  · have := (Complex.abs_im_le_norm _).trans hn
    simpa using this

/-- **The hubs.** All late points of a disc are joined in small discs to points of one level. -/
theorem exists_hub {L : ℂ → ℝ → ℂ} (hT : Tame L) (hH : HubAt L) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l, ∀ m, ∀ x ∈ mesh m, ‖x‖ ≤ B → ∃ y ∈ mesh l, Joined (L x) (L y) (closedBall x δ) := by
  obtain ⟨ρ, h0, h1, hH⟩ := hH
  obtain ⟨N, hN⟩ := exists_nat_ge (B + 1)
  obtain ⟨l₀, hl₀⟩ := hH N
  set c := (1 - ρ)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (by linarith)
  have hcρ : c * ρ + 1 = c := by
    have : c * (1 - ρ) = 1 := inv_mul_cancel₀ (by linarith)
    linarith
  have hlim : Tendsto (fun l : ℕ => c * ρ ^ l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul c
  obtain ⟨l, hl, hll⟩ := ((hlim.eventually_lt_const (lt_min hδ one_pos)).and (eventually_ge_atTop l₀)).exists
  have hlδ := hl.trans_le (min_le_left _ _)
  have hl1 := hl.trans_le (min_le_right _ _)
  have hanti : ∀ m, l ≤ m → c * ρ ^ m ≤ c * ρ ^ l := fun m hm =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1.le hm) hc0.le
  -- the chain, from the level `m` down to the level `l`
  have key : ∀ m, l ≤ m → ∀ x ∈ mesh m, ‖x‖ ≤ B + c * ρ ^ m →
      ∃ y ∈ mesh l, Joined (L x) (L y) (closedBall x (δ - c * ρ ^ m)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      exact fun x hx _ => ⟨x, hx, joined_self (hT.ridge l x hx).bot (closedBall_mem_nhds _ (by linarith))⟩
    | succ m hm ih =>
      intro x hx hB
      have e1 : c * ρ ^ (m + 1) + ρ ^ m = c * ρ ^ m := by
        have : c * ρ ^ (m + 1) + ρ ^ m = (c * ρ + 1) * ρ ^ m := by ring
        rw [this, hcρ]
      have e2 := hanti (m + 1) (by omega)
      obtain ⟨y, hy, hj⟩ := hl₀ m (hll.trans hm) x hx (by linarith)
      have hyx : y ∈ closedBall x (ρ ^ m) :=
        hj.symm.start_mem isClosed_closedBall (hT.ridge m y hy).bot
      have hd : ‖y - x‖ ≤ ρ ^ m := by rw [← dist_eq_norm]; exact hyx
      have hn : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        have := norm_add_le x (y - x); rwa [add_sub_cancel] at this
      obtain ⟨w, hw, hj'⟩ := ih y hy (by linarith)
      refine ⟨w, hw, (hj.trans hj').widen (union_subset (closedBall_subset_closedBall ?_)
        (closedBall_subset_closedBall' ?_))⟩
      · have := hanti m hm; linarith
      · have : dist y x ≤ ρ ^ m := hyx
        linarith
  refine ⟨l, fun m x hx hB => ?_⟩
  have hp : 0 < c * ρ ^ max l m := by positivity
  obtain ⟨y, hy, hj⟩ := key (max l m) (le_max_left _ _) x (mesh_mono (le_max_right _ _) hx) (by linarith)
  exact ⟨y, hy, hj.widen (closedBall_subset_closedBall (by linarith))⟩

end IGBlueprint.Lib.N31_1Fin
