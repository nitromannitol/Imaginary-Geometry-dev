import IGBlueprint.Lib.N48_4FinSht

/-!
# Node 48.4: one sheet for the whole path, end of the proof

`mdl`: the model path in the logarithmic plane. The path `S` is on one sheet over the model path at each time, and the sheet is locally constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l l' : Lens} {u w p q : Lens → ℝ} {s t : ℝ}

open Classical in
/-- **The model path.** -/
def mdl (a : Passage) (T : Set Lens) (B : Lens → Curve) (φ : Lens → ℝ → ℝ) (w : Lens → ℝ) (s : ℝ) : ℂ :=
  if h : ∃ x : Lens × ℝ, x.1 ∈ T ∧ x.2 ∈ Ioo (0:ℝ) 1 ∧ φ x.1 x.2 = s then lp B h.choose.1 h.choose.2 else a.pos (lt (pos T φ w s))

theorem deck_inj {i j : ℤ} {z : ℂ} (h : deck i z = deck j z) : i = j := by
  simp only [deck] at h
  have h5 := mul_right_cancel₀ Complex.I_ne_zero (add_left_cancel h)
  have h6 : (fullTurn : ℂ) ≠ 0 := by exact_mod_cast ft
  exact_mod_cast mul_left_cancel₀ h6 h5

theorem deck_near {i j : ℤ} {z z' : ℂ} (h : ‖z - z'‖ < 1) (h' : ‖deck i z - deck j z'‖ < 1) : i = j := by
  by_contra hne
  have h1 : deck i z - deck j z' - (z - z') = ((fullTurn * ((i - j : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [deck]; push_cast; ring
  have h2 : ‖deck i z - deck j z' - (z - z')‖ < 2 := by
    have := norm_sub_le (deck i z - deck j z') (z - z')
    linarith
  rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul] at h2
  have h3 : (1:ℝ) ≤ |((i - j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
  have h4 : 2 < |fullTurn| := by
    unfold fullTurn; rw [abs_of_pos (by positivity)]; linarith [Real.pi_gt_three]
  nlinarith

namespace Dat

variable (H : Dat a c T B φ S u w p q)
include H

theorem mdl_out (hs : Out T φ s) : mdl a T B φ w s = a.pos (lt (pos T φ w s)) := by
  refine dite_eq_right ?_
  rintro ⟨x, hx, hv, e⟩
  have h1 := (H.pre.inside hx).1 ⟨x.2, hv, e⟩
  rcases hs x.1 hx with h | h <;> linarith [h1.1, h1.2]

theorem mdl_lens (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : mdl a T B φ w (φ l v) = lp B l v := by
  rcases Icc_cases hv with rfl | rfl | hv
  · have h1 := H.pos_ioo (H.out_zero hl)
    rw [H.pos_zero hl] at h1
    rw [H.mdl_out (H.out_zero hl), H.pos_zero hl, H.pre.lp_zero H.cof hl h1]
  · have h1 := H.pos_ioo (H.out_one hl)
    rw [H.pos_one hl] at h1
    rw [H.mdl_out (H.out_one hl), H.pos_one hl, H.pre.lp_one H.cof hl h1]
  · have h : ∃ x : Lens × ℝ, x.1 ∈ T ∧ x.2 ∈ Ioo (0:ℝ) 1 ∧ φ x.1 x.2 = φ l v := ⟨(l, v), hl, hv, rfl⟩
    rw [mdl, dite_eq_left h]
    obtain ⟨h1, h2, h3⟩ := h.choose_spec
    have e : h.choose.1 = l := H.pre.disj _ h1 l hl ⟨φ l v, ⟨_, h2, h3⟩, v, hv, rfl⟩
    rw [e] at h3 ⊢
    rw [(H.pre.mono l hl).injOn (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self hv) h3]

theorem mdl_near (hs : Out T φ s) {N : Set ℂ} (hN : IsOpen N) (hsN : mdl a T B φ w s ∈ N) :
    ∀ᶠ t in 𝓝 s, (∃ l ∈ T, (φ l 0 = s ∨ φ l 1 = s) ∧ ∃ v ∈ Icc (0:ℝ) 1, φ l v = t) ∨ mdl a T B φ w t ∈ N := by
  have hyi := H.pos_ioo hs
  rw [H.mdl_out hs] at hsN
  obtain ⟨δ, hδ, h1⟩ := small H.pre.str H.cof H.pos_mem hyi hN hsN
  have hco : ContinuousAt (fun y => a.pos (lt y)) (pos T φ w s) :=
    H.pre.str.la.cont.continuousAt.comp (f := lt) (continuousOn_lt.continuousAt (Ioo_mem_nhds hyi.1 hyi.2))
  obtain ⟨δ', hδ', h2⟩ := Metric.mem_nhds_iff.1 (hco (hN.mem_nhds hsN))
  filter_upwards [H.near hs (lt_min hδ hδ')] with t ht
  rcases ht with h | ⟨l, hl, ⟨v, hv, rfl⟩, h3, h4⟩ | ⟨h3, h4⟩
  · exact .inl h
  · right
    rw [H.mdl_lens hl (Ioo_subset_Icc_self hv)]
    have := min_le_left δ δ'
    exact h1 l hl (by linarith) (by linarith) (H.pre.toBase.lp_mem hl (Ioo_subset_Icc_self hv))
  · right
    rw [H.mdl_out h3]
    exact h2 (show _ ∈ ball _ _ by rw [mem_ball, Real.dist_eq]; exact h4.trans_le (min_le_right _ _))

theorem lift (hl : l ∈ T) : ∃ n : ℤ, ∀ v ∈ Icc (0:ℝ) 1, S (φ l v) = deck n (mdl a T B φ w (φ l v)) := by
  obtain ⟨n, hn⟩ := lift_deck (f := fun r => S (φ l r)) (H.pre.cS.comp_continuousOn (H.pre.cont l hl)) (H.pre.toBase.lp_cont hl)
    fun r hr => H.pre.path l hl r hr
  exact ⟨n, fun v hv => by rw [H.mdl_lens hl hv]; exact hn v hv⟩

theorem out_or (s : ℝ) : Out T φ s ∨ ∃ l ∈ T, ∃ v ∈ Ioo (0:ℝ) 1, φ l v = s := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  refine h1 fun l hl => ?_
  by_contra h3
  push Not at h3
  obtain ⟨v, hv, e⟩ := (H.pre.inside hl).2 h3
  exact h2 l hl v hv e

theorem exists_deck (s : ℝ) : ∃ n : ℤ, S s = deck n (mdl a T B φ w s) := by
  by_cases hp : ∃ l ∈ T, ∃ v ∈ Icc (0:ℝ) 1, φ l v = s
  · obtain ⟨l, hl, v, hv, rfl⟩ := hp
    obtain ⟨n, hn⟩ := H.lift hl
    exact ⟨n, hn v hv⟩
  have hs : Out T φ s := (H.out_or s).resolve_right fun ⟨l, hl, v, hv, e⟩ => hp ⟨l, hl, v, Ioo_subset_Icc_self hv, e⟩
  refine exp_eq_deck ?_
  by_contra hne
  obtain ⟨U, V, hU, hV, hsU, hsV, hd⟩ := t2_separation hne
  have h1 := H.mdl_near hs (hV.preimage Complex.continuous_exp) hsV
  have h2 : ∀ᶠ t in 𝓝 s, Complex.exp (S t) ∈ U := (Complex.continuous_exp.comp H.pre.cS).continuousAt.eventually_mem (hU.mem_nhds hsU)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  obtain ⟨l, hl, t, ht, v, hv, rfl⟩ := H.pre.dens s (s + ε) (by linarith)
  obtain ⟨h3, h4⟩ := hb (y := φ l v) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  rcases h3 with ⟨l', hl', h5, -⟩ | h5
  · rcases h5 with h5 | h5
    · exact hp ⟨l', hl', 0, i0, h5⟩
    · exact hp ⟨l', hl', 1, i1, h5⟩
  · have hvI := Ioo_subset_Icc_self hv
    rw [mem_preimage, H.mdl_lens hl hvI, ← H.pre.path l hl v hvI] at h5
    exact disjoint_left.1 hd h4 h5

theorem deck_loc {n : ℤ} (h : S s = deck n (mdl a T B φ w s)) : ∀ᶠ t in 𝓝 s, ∀ m : ℤ, S t = deck m (mdl a T B φ w t) → m = n := by
  rcases H.out_or s with hs | ⟨l, hl, v, hv, rfl⟩
  · have h1 := H.mdl_near hs isOpen_ball (mem_ball_self (x := mdl a T B φ w s) one_pos)
    have h2 : ∀ᶠ t in 𝓝 s, S t ∈ ball (S s) 1 := H.pre.cS.continuousAt.eventually_mem (ball_mem_nhds _ one_pos)
    filter_upwards [h1, h2] with t h3 h4 m hm
    rcases h3 with ⟨l, hl, h5, v, hv, rfl⟩ | h5
    · obtain ⟨n', hn'⟩ := H.lift hl
      have e1 : m = n' := deck_inj (hm.symm.trans (hn' v hv))
      have e2 : n = n' := by
        rcases h5 with rfl | rfl
        · exact deck_inj (h.symm.trans (hn' 0 i0))
        · exact deck_inj (h.symm.trans (hn' 1 i1))
      rw [e1, e2]
    · rw [mem_ball, dist_eq_norm] at h4 h5
      rw [hm, h] at h4
      exact deck_near h5 h4
  · obtain ⟨n', hn'⟩ := H.lift hl
    have e2 : n = n' := deck_inj (h.symm.trans (hn' v (Ioo_subset_Icc_self hv)))
    obtain ⟨h1, h2⟩ := (H.pre.inside hl).1 ⟨v, hv, rfl⟩
    filter_upwards [Ioo_mem_nhds h1 h2] with t ht m hm
    obtain ⟨r, hr, rfl⟩ := (H.pre.inside hl).2 ht
    rw [e2]; exact deck_inj (hm.symm.trans (hn' r (Ioo_subset_Icc_self hr)))

end Dat

/-- **One sheet for the whole path.** -/
theorem Pre.exists_run (H : Pre a c T B φ S) : ∃ n : ℤ, Run a c T B φ fun s => deck n (S s) := by
  obtain ⟨u, w, p, q, hC, W, -⟩ := exists_wal H.str H.inc H.all H.one
  have HD : Dat a c T B φ S u w p q := ⟨H, hC, W⟩
  choose J hJ using HD.exists_deck
  have hloc : IsLocallyConstant J := (IsLocallyConstant.iff_eventually_eq J).2 fun s => (HD.deck_loc (hJ s)).mono fun t ht => ht _ (hJ t)
  have hall : ∀ s, J s = J 0 := fun s => hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  set n := J 0
  have hS : ∀ s, deck (-n) (S s) = mdl a T B φ w s := fun s => by
    rw [hJ s, hall s]; simp only [deck]; push_cast; ring
  have hre : Complex.re ∘ (fun s => deck (-n) (S s)) = Complex.re ∘ S := by
    funext s; simp [deck, Complex.mul_re]
  have hB := H.toBase
  refine ⟨-n, { hB with cS := H.cS.add continuous_const, top := hre ▸ H.top, bot := hre ▸ H.bot, path := fun l hl v hv => ?_, cov := fun s => ?_ }⟩
  · rw [hS, HD.mdl_lens hl hv]
  · rcases HD.out_or s with h | ⟨l, hl, v, hv, e⟩
    · right
      have hyi := HD.pos_ioo h
      obtain ⟨z, hz, e⟩ := W.con _ HD.pos_mem hyi
      rw [lineArc_mid hyi] at e
      show deck (-n) (S s) ∈ _
      rw [hS, HD.mdl_out h, pk_injective e]; exact hz
    · exact .inl ⟨l, hl, v, hv, e⟩

end IGBlueprint.Lib.N48_4Fin
