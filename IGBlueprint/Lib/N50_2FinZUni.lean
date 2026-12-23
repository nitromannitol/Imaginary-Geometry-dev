import IGBlueprint.Lib.N31_2FinDefs

/-!
# Node 50.2, step `LastStep`: a path from a point which no path of the family starts from

`exists_limit`: let the paths `x w` from the points `w` have finite nets near `p`. For each ultrafilter of points `w` which tends to `p` there is one
path `A` from `p` which is joined, in each ball about `p`, to almost all of these paths.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Mat)
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N31_2Fin (Nets dy)

variable {x y z : ℝ → ℂ} {s t : ℝ} {V W : Set ℂ} {p : ℂ}

/-- A match can be started later; the skipped part of the second path is a part of the first, in the same order. -/
theorem later_pt {s' : ℝ} (h : Mat x y s t) (hs : s ≤ s') :
    ∃ t', t ≤ t' ∧ Mat x y s' t' ∧ ∀ r ∈ Icc t t', ∃ q ∈ Icc s s', y r = x q ∧ (r < t' → q < s') := by
  obtain ⟨e, he⟩ := h
  let a : Ici s := ⟨s', hs⟩
  have hq : ∀ q : Ici ((e a : Ici t) : ℝ), (q : ℝ) ∈ Ici t := fun q => mem_Ici.2 (le_trans (mem_Ici.1 (e a).2) (mem_Ici.1 q.2))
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
  refine ⟨_, (e a).2, ⟨f, fun r => he ⟨r, hs.trans r.2⟩⟩, fun r hr => ?_⟩
  have h2 : e.symm ⟨r, hr.1⟩ ≤ a := by rw [e.symm_apply_le]; exact hr.2
  have h3 := he (e.symm ⟨r, hr.1⟩)
  rw [e.apply_symm_apply] at h3
  refine ⟨_, ⟨(e.symm ⟨r, hr.1⟩).2, h2⟩, h3, fun hlt => ?_⟩
  have h4 : e.symm ⟨r, hr.1⟩ < a := by rw [e.symm_apply_lt]; exact hlt
  exact h4

theorem later_on {s' : ℝ} (h : Mat x y s t) (hs : s ≤ s') (hx : ∀ r ∈ Icc s s', x r ∈ V) :
    ∃ t', t ≤ t' ∧ Mat x y s' t' ∧ ∀ r ∈ Icc t t', y r ∈ V := by
  obtain ⟨t', h1, h2, h3⟩ := later_pt h hs
  refine ⟨t', h1, h2, fun r hr => ?_⟩
  obtain ⟨q, hq, e, -⟩ := h3 r hr
  rw [e]; exact hx q hq

theorem joined_symm (h : Joined x y V) : Joined y x V := by
  obtain ⟨s, t, m, a, b⟩ := h; exact ⟨t, s, m.symm, b, a⟩

theorem joined_later {r : ℝ} (m : Mat z x s t) (h1 : ∀ v ≤ s, z v ∈ V) (h2 : ∀ v ≤ t, x v ∈ V) (hr : s ≤ r) (h3 : ∀ v ∈ Icc s r, z v ∈ V) :
    ∃ u, Mat z x r u ∧ (∀ v ≤ r, z v ∈ V) ∧ ∀ v ≤ u, x v ∈ V := by
  obtain ⟨u, hu, m', h⟩ := later_on m hr h3
  refine ⟨u, m', fun v hv => ?_, fun v hv => ?_⟩
  · rcases le_total v s with h' | h'
    · exact h1 v h'
    · exact h3 v ⟨h', hv⟩
  · rcases le_total v t with h' | h'
    · exact h2 v h'
    · exact h v ⟨h', hv⟩

/-- Two paths which one path joins are joined. -/
theorem joined_link (h : Joined z x V) (h' : Joined z y W) (hW : W ⊆ V) : Joined y x V := by
  obtain ⟨s, t, m, a1, a2⟩ := h
  obtain ⟨s', t', m', b1, b2⟩ := h'
  have b1' : ∀ v ≤ s', z v ∈ V := fun v hv => hW (b1 v hv)
  have b2' : ∀ v ≤ t', y v ∈ V := fun v hv => hW (b2 v hv)
  rcases le_total s s' with h | h
  · obtain ⟨u, m2, -, h2⟩ := joined_later m a1 a2 h fun v hv => b1' v hv.2
    exact ⟨t', u, m'.symm.trans m2, b2', h2⟩
  · obtain ⟨u, m2, -, h2⟩ := joined_later m' b1' b2' h fun v hv => a1 v hv.2
    exact ⟨u, t, m2.symm.trans m, h2, a2⟩

/-- The first exit of a path from an open set. -/
theorem exists_exit (hx : Continuous x) (hV : IsOpen V) (h0 : ∀ᶠ r in atBot, x r ∈ V) (h1 : ∃ r, x r ∉ V) :
    ∃ T, x T ∉ V ∧ ∀ r < T, x r ∈ V := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 h0
  have hc : IsClosed {r | x r ∉ V} := (hV.preimage hx).isClosed_compl
  have hb : BddBelow {r | x r ∉ V} := ⟨a, fun r hr => by
    by_contra h; exact hr (ha r (not_le.1 h).le)⟩
  exact ⟨sInf {r | x r ∉ V}, hc.csInf_mem h1 hb, fun r hr => by
    by_contra h; exact absurd (csInf_le hb h) (not_le.2 hr)⟩

/-- A path which is joined to `y` in `V` agrees with `y` from the exit of `y` on. -/
theorem mat_exit (h : Joined x y V) {T : ℝ} (hT : y T ∉ V) (hT' : ∀ r < T, y r ∈ V) : ∃ s, Mat x y s T ∧ ∀ r < s, x r ∈ V := by
  obtain ⟨s, t, m, a1, a2⟩ := h
  have ht : t < T := by
    by_contra h; exact hT (a2 T (not_lt.1 h))
  obtain ⟨u, hu, m', h3⟩ := later_pt m.symm ht.le
  refine ⟨u, m'.symm, fun r hr => ?_⟩
  rcases le_or_gt r s with h | h
  · exact a1 r h
  · obtain ⟨q, -, e, hq⟩ := h3 r ⟨h.le, hr.le⟩
    rw [e]; exact hT' q (hq hr)

/-- An order isomorphism of half-lines is extended to the left. -/
theorem glue_iso {a b c d : ℝ} (hab : a < b) (hcd : c < d) (φ : Ici b ≃o Ici d) :
    ∃ ψ : Ici a ≃o Ici c, ∀ (r : ℝ) (h : b ≤ r) (h' : a ≤ r), (ψ ⟨r, h'⟩ : ℝ) = φ ⟨r, h⟩ := by
  set m := (d - c) / (b - a) with hm
  have hm0 : 0 < m := div_pos (by linarith) (by linarith)
  have hmd : c + (b - a) * m = d := by rw [hm]; field_simp [(sub_pos.2 hab).ne']; ring
  let f : ℝ → ℝ := fun r => if h : b ≤ r then φ ⟨r, h⟩ else c + (r - a) * m
  have f1 : ∀ r (h : b ≤ r), f r = φ ⟨r, h⟩ := fun r h => dite_eq_left h
  have f2 : ∀ r, r < b → f r = c + (r - a) * m := fun r h => dite_eq_right (not_le.2 h)
  have hlt : ∀ r, r < b → f r < d := fun r h => by
    rw [f2 r h, ← hmd]; have := mul_lt_mul_of_pos_right (show r - a < b - a by linarith) hm0; linarith
  have hmono : StrictMono f := fun r r' h => by
    rcases lt_or_ge r' b with h' | h'
    · rw [f2 r (h.trans h'), f2 r' h']
      have := mul_lt_mul_of_pos_right (show r - a < r' - a by linarith) hm0; linarith
    · rcases lt_or_ge r b with h2 | h2
      · exact (hlt r h2).trans_le (by rw [f1 r' h']; exact (φ ⟨r', h'⟩).2)
      · rw [f1 r h2, f1 r' h']
        exact φ.strictMono (show (⟨r, h2⟩ : Ici b) < ⟨r', h'⟩ from h)
  have hmaps : ∀ r : Ici a, f r ∈ Ici c := fun r => by
    rcases lt_or_ge (r : ℝ) b with h | h
    · rw [f2 _ h]; exact mem_Ici.2 (by have := mul_nonneg (sub_nonneg.2 r.2) hm0.le; linarith)
    · rw [f1 _ h]; exact mem_Ici.2 (hcd.le.trans (φ ⟨r, h⟩).2)
  have hsurj : Function.Surjective fun r : Ici a => (⟨f r, hmaps r⟩ : Ici c) := fun q => by
    rcases lt_or_ge (q : ℝ) d with h | h
    · have hlt : a + (q - c) / m < b := by
        have : (q - c) / m < b - a := by rw [div_lt_iff₀ hm0]; linarith
        linarith
      refine ⟨⟨a + (q - c) / m, mem_Ici.2 (by have := div_nonneg (sub_nonneg.2 q.2) hm0.le; linarith)⟩, Subtype.ext ?_⟩
      show f (a + (q - c) / m) = q
      rw [f2 _ hlt]; field_simp; ring
    · refine ⟨⟨φ.symm ⟨q, h⟩, mem_Ici.2 (hab.le.trans (φ.symm ⟨q, h⟩).2)⟩, Subtype.ext ?_⟩
      show f (φ.symm ⟨q, h⟩) = q
      rw [f1 _ (φ.symm ⟨q, h⟩).2, Subtype.coe_eta, φ.apply_symm_apply]
  refine ⟨StrictMono.orderIsoOfSurjective _ (fun r r' h => hmono h) hsurj, fun r h h' => f1 r h⟩

/-- Two half-lines. -/
def shiftIso (a b : ℝ) : Ici a ≃o Ici b where
  toFun r := ⟨r - a + b, mem_Ici.2 (by linarith [mem_Ici.1 r.2])⟩
  invFun r := ⟨r - b + a, mem_Ici.2 (by linarith [mem_Ici.1 r.2])⟩
  left_inv r := Subtype.ext (by show (r : ℝ) - a + b - b + a = r; ring)
  right_inv r := Subtype.ext (by show (r : ℝ) - b + a - a + b = r; ring)
  map_rel_iff' {r r'} := by
    show (r : ℝ) - a + b ≤ r' - a + b ↔ (r : ℝ) ≤ r'
    constructor <;> intro h <;> linarith

/-- **The union of the tails** of a sequence of paths, each of which joins the one before. -/
theorem exists_union {y : ℕ → ℝ → ℂ} {S T : ℕ → ℝ} (hy : ∀ n, Continuous (y n)) (hm : ∀ n, Mat (y (n + 1)) (y n) (S n) (T n))
    (hlt : ∀ n, T (n + 1) < S n) : ∃ (A : ℝ → ℂ) (σ : ∀ n : ℕ, Ici (-(n : ℝ)) ≃o Ici (T n)), Continuous A ∧
      (∀ (n : ℕ) (r : ℝ) (h : -(n : ℝ) ≤ r), A r = y n (σ n ⟨r, h⟩)) ∧
      ∀ (n : ℕ) (r : ℝ) (h : -((n + 1 : ℕ) : ℝ) ≤ r), r ≤ -(n : ℝ) → (σ (n + 1) ⟨r, h⟩ : ℝ) ≤ S n := by
  choose e he using fun n => (hm n).symm
  have hn : ∀ n : ℕ, -((n + 1 : ℕ) : ℝ) < -(n : ℝ) := fun n => by push_cast; linarith
  choose g hg using fun (n : ℕ) (φ : Ici (-(n : ℝ)) ≃o Ici (T n)) => glue_iso (hn n) (hlt n) (φ.trans (e n))
  let σ : ∀ n : ℕ, Ici (-(n : ℝ)) ≃o Ici (T n) := fun n => Nat.rec (shiftIso _ _) (fun n φ => g n φ) n
  have hσ : ∀ (n : ℕ) (r : ℝ) (h : -(n : ℝ) ≤ r) (h' : -((n + 1 : ℕ) : ℝ) ≤ r), (σ (n + 1) ⟨r, h'⟩ : ℝ) = e n (σ n ⟨r, h⟩) := fun n r h h' =>
    hg n (σ n) r h h'
  have h1 : ∀ (n : ℕ) (r : ℝ) (h : -(n : ℝ) ≤ r) (h' : -((n + 1 : ℕ) : ℝ) ≤ r), y (n + 1) (σ (n + 1) ⟨r, h'⟩) = y n (σ n ⟨r, h⟩) := fun n r h h' => by
    rw [hσ n r h h', he]
  have h2 : ∀ n m : ℕ, n ≤ m → ∀ (r : ℝ) (h : -(n : ℝ) ≤ r) (h' : -(m : ℝ) ≤ r), y m (σ m ⟨r, h'⟩) = y n (σ n ⟨r, h⟩) := fun n m hnm => by
    induction m, hnm using Nat.le_induction with
    | base => intro r h h'; rfl
    | succ m hm ih =>
      intro r h h'
      have h3 : -(m : ℝ) ≤ r := (neg_le_neg (Nat.cast_le.2 hm)).trans h
      rw [h1 m r h3 h', ih r h h3]
  have hc : ∀ r : ℝ, -((⌈-r⌉₊ : ℕ) : ℝ) ≤ r := fun r => by linarith [Nat.le_ceil (-r)]
  let A : ℝ → ℂ := fun r => y ⌈-r⌉₊ (σ ⌈-r⌉₊ ⟨r, hc r⟩)
  have hA : ∀ (n : ℕ) (r : ℝ) (h : -(n : ℝ) ≤ r), A r = y n (σ n ⟨r, h⟩) := fun n r h =>
    (h2 _ n (Nat.ceil_le.2 (by linarith)) r (hc r) h).symm
  refine ⟨A, σ, ?_, hA, fun n r h hr => ?_⟩
  · refine continuous_iff_continuousAt.2 fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-r)
    have h3 : ContinuousOn A (Ici (-(n : ℝ))) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (Ici (-(n : ℝ))).domRestrict A = fun q => y n (σ n q) := funext fun q => hA n q q.2
      rw [this]
      exact (hy n).comp (continuous_subtype_val.comp (σ n).continuous)
    exact h3.continuousAt (Ici_mem_nhds (by linarith))
  · have h3 : (⟨r, h⟩ : Ici (-((n + 1 : ℕ) : ℝ))) ≤ ⟨-(n : ℝ), (hn n).le⟩ := hr
    have h4 : (σ (n + 1) ⟨r, h⟩ : ℝ) ≤ σ (n + 1) ⟨-(n : ℝ), (hn n).le⟩ := (σ (n + 1)).monotone h3
    refine h4.trans_eq ?_
    rw [hσ n _ le_rfl]
    have h5 := N28_4Fin.iso_base (σ n)
    have h6 : σ n ⟨-(n : ℝ), mem_Ici.2 le_rfl⟩ = ⟨T n, mem_Ici.2 le_rfl⟩ := Subtype.ext h5
    rw [h6]
    exact N28_4Fin.iso_base (e n)

/-- **The path from `p`.** -/
theorem exists_limit {x : ℂ → ℝ → ℂ} (hx : ∀ w ∈ dy, Continuous (x w)) (hb : ∀ w ∈ dy, Tendsto (x w) atBot (𝓝 w))
    (ht : ∀ w ∈ dy, Tendsto (x w) atTop (Bornology.cobounded ℂ)) (hN : Nets x) (𝒱 : Ultrafilter ℂ) (h𝒱 : (𝒱 : Filter ℂ) ≤ 𝓝 p)
    (hd : ∀ᶠ w in (𝒱 : Filter ℂ), w ∈ dy) :
    ∃ A : ℝ → ℂ, Continuous A ∧ Tendsto A atBot (𝓝 p) ∧ (∀ ε > 0, ∀ᶠ w in (𝒱 : Filter ℂ), Joined A (x w) (ball p ε)) ∧
      ∀ r : ℝ, ∃ w ∈ dy, ∃ s ≤ r, ∃ t, Mat A (x w) s t := by
  let ρ : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hρ : ∀ n, 0 < ρ n := fun n => by positivity
  have hρ' : ∀ n, ρ (n + 1) = ρ n / 2 := fun n => by show (1 / 2 : ℝ) ^ (n + 1) = _; rw [pow_succ]; ring
  have pick : ∀ n, ∃ j ∈ dy ∩ ball p (2 * ρ n), ∀ᶠ w in (𝒱 : Filter ℂ), Joined (x w) (x j) (ball p (2 * ρ n)) := fun n => by
    obtain ⟨J, hJ, hJs, h⟩ := hN p (ρ n) (hρ n)
    have h1 : ⋃ j ∈ J, {w | Joined (x w) (x j) (ball p (2 * ρ n))} ∈ 𝒱 := by
      have := hd.and (h𝒱 (ball_mem_nhds p (hρ n)))
      filter_upwards [this] with w hw
      obtain ⟨j, hj, h2⟩ := h w hw
      exact mem_biUnion hj h2
    obtain ⟨j, hj, h2⟩ := (Ultrafilter.finite_biUnion_mem_iff hJ).1 h1
    exact ⟨j, hJs hj, h2⟩
  choose j hj hjw using pick
  have hexit : ∀ n, ∃ T, x (j n) T ∉ ball p (2 * ρ n) ∧ ∀ r < T, x (j n) r ∈ ball p (2 * ρ n) := fun n => by
    refine exists_exit (hx _ (hj n).1) isOpen_ball ((hb _ (hj n).1).eventually (isOpen_ball.mem_nhds (hj n).2)) ?_
    obtain ⟨r, hr⟩ := ((ht _ (hj n).1).eventually (Bornology.isBounded_def.1 (isBounded_ball (x := p) (r := 2 * ρ n)))).exists
    exact ⟨r, hr⟩
  choose T hT hT' using hexit
  have hsub : ∀ n, closedBall p (2 * ρ (n + 1)) ⊆ ball p (2 * ρ n) := fun n =>
    closedBall_subset_ball (by rw [hρ']; linarith [hρ n])
  have hlink : ∀ n, ∃ s, Mat (x (j (n + 1))) (x (j n)) s (T n) ∧ ∀ r < s, x (j (n + 1)) r ∈ ball p (2 * ρ n) := fun n => by
    obtain ⟨w, h1, h2⟩ := ((hjw n).and (hjw (n + 1))).exists
    exact mat_exit (joined_link h1 h2 (ball_subset_closedBall.trans (hsub n))) (hT n) (hT' n)
  choose S hS hS' using hlink
  have cl : ∀ n, ∀ r ≤ T n, x (j n) r ∈ closedBall p (2 * ρ n) := fun n r hr => by
    have h1 : r ∈ closure (Iio (T n)) := by rw [closure_Iio]; exact hr
    exact closure_minimal (s := x (j n) '' Iio (T n)) (by rintro _ ⟨v, hv, rfl⟩; exact ball_subset_closedBall (hT' n v hv)) isClosed_closedBall
      (image_closure_subset_closure_image (hx _ (hj n).1) (mem_image_of_mem _ h1))
  have hlt : ∀ n, T (n + 1) < S n := fun n => by
    by_contra h
    have h1 := hsub n (cl (n + 1) _ (not_lt.1 h))
    rw [(hS n).pos] at h1
    exact hT n h1
  obtain ⟨A, σ, hA, hσ, hσ'⟩ := exists_union (fun n => hx _ (hj n).1) hS hlt
  have hcl : ∀ (n : ℕ) (r : ℝ), r ≤ -(n : ℝ) → A r ∈ closedBall p (2 * ρ n) := fun n r hr => by
    have key : ∀ m n : ℕ, n ≤ m → closedBall p (2 * ρ m) ⊆ closedBall p (2 * ρ n) := fun m n hmn =>
      closedBall_subset_closedBall (by
        have : ρ m ≤ ρ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
        linarith)
    -- the integer interval which contains `r`
    set m := ⌊-r⌋₊ with hm
    have h0 : 0 ≤ -r := (Nat.cast_nonneg n).trans (by linarith)
    have h1 : (m : ℝ) ≤ -r := Nat.floor_le h0
    have h2 : -r < m + 1 := Nat.lt_floor_add_one _
    have h3 : -((m + 1 : ℕ) : ℝ) ≤ r := by push_cast; linarith
    have hnm : n ≤ m := Nat.le_floor (by linarith)
    refine key m n hnm ?_
    rw [hσ (m + 1) r h3]
    have h4 := hσ' m r h3 (by linarith)
    rcases h4.eq_or_lt with h5 | h5
    · rw [h5, (hS m).pos]; exact cl m _ le_rfl
    · exact ball_subset_closedBall (hS' m _ h5)
  have hρ0 : Tendsto (fun n => 2 * ρ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
    rwa [mul_zero] at this
  refine ⟨A, hA, Metric.tendsto_nhds.2 fun ε hε => ?_, fun ε hε => ?_, fun r => ?_⟩
  · obtain ⟨n, hn⟩ := (hρ0.eventually (gt_mem_nhds hε)).exists
    filter_upwards [eventually_le_atBot (-(n : ℝ))] with r hr
    exact (mem_closedBall.1 (hcl n r hr)).trans_lt hn
  · obtain ⟨n, hn⟩ := (hρ0.eventually (gt_mem_nhds hε)).exists
    have hb' : closedBall p (2 * ρ n) ⊆ ball p ε := closedBall_subset_ball hn
    filter_upwards [hjw n] with w hw
    obtain ⟨s, m, h1⟩ := mat_exit hw (hT n) (hT' n)
    refine ⟨-(n : ℝ), s, Mat.trans ⟨σ n, fun r => (hσ n r r.2).symm⟩ m.symm, fun r hr => hb' (hcl n r hr), fun r hr => hb' ?_⟩
    rcases hr.eq_or_lt with rfl | hr
    · rw [m.pos]; exact cl n _ le_rfl
    · exact ball_subset_closedBall (h1 r hr)
  · obtain ⟨n, hn⟩ := exists_nat_ge (-r)
    exact ⟨j n, (hj n).1, -(n : ℝ), by linarith, T n, σ n, fun r => (hσ n r r.2).symm⟩

end IGBlueprint.Lib.N50_2Fin.LastZ
