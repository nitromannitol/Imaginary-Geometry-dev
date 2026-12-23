import IGBlueprint.Lib.N31_7FinBase
import IGBlueprint.Lib.N28_4FinTrial
import IGBlueprint.Lib.N31_2FinRec

/-!
# Node 31.7: rays from seeds on both sides of a ray merge with it nearby

`ae_land`: for a rational time and a base point off the stopped path, node 27.1 gives a ray from a seed in the free disc about
the base point which lands on the path near the closest point, with height difference zero, and so merges with it (after
`N28_4Fin.ae_merge_rational`). `forkStep`: with base points on both sides (`exists_base_side`) this is `ForkStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N31_2Fin (dy)

/-- The receiver seed followed by the other seeds. -/
def zq (z : ℂ) (q : ℕ → ℂ) : ℕ → ℂ
  | 0 => z
  | n + 1 => q n

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- **Landing in the free disc of a base point.** -/
theorem ae_land (h1 : Frozen27_1) (h27 : N28_4Fin.Frozen27_5) (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ)
    {q : ℕ → ℂ} (hqi : Function.Injective q) (hqd : DenseRange q) :
    ∀ᵐ h ∂plaw (sd k), ∀ (T₀ : ℚ) (m : ℕ), Based (ln F θ z h) z T₀ (q m) →
      ∀ O ∈ 𝓝 (ln F θ z h (ft (q m) T₀ (ln F θ z h))), ∃ l, dist (q l) (q m) < ds (q m) T₀ (ln F θ z h) ∧
        ∃ s t : ℝ, s < T₀ ∧ Co (ln F θ z h) (ln F θ (q l) h) s t ∧ ∀ r ≤ t, ln F θ (q l) h r ∈ O := by
  have hprob := isProb_plaw (good hk)
  choose S hSm hS hS' using fun n => exists_ray_sample hk hF θ (zq z q n)
  let γ : PlaneField → ℕ → Ray := fun h n => S n h
  have hγ : Measurable γ := measurable_pi_iff.2 hSm
  have hfam : OrdinaryFamily (.plane (sd k).r) k (plaw (sd k)) (zq z q) (fun _ => θ) id γ :=
    ⟨hk, fits_plane hk, hprob, ⟨aemeasurable_id, Measure.map_id⟩, hS,
      indep_graph (h := (id : PlaneField → PlaneField)) measurable_id hγ⟩
  have hshr := (h1 k hk).2 (.plane (sd k).r) (plaw (sd k)) (zq z q) θ id γ hfam
  -- all choices of a rational time, a base point, a stage and a side
  let V := around (Background.plane (sd k).r).U (zq z q 0)
  have hV : V = ⊤ := N25_1Fin.around_top rfl _
  let ζ : ℕ → Ray → ℝ → ℂ := fun i H t => (H i).η t + z
  have hζ : ∀ i, Measurable (ζ i) := fun i => measurable_pi_iff.2 fun t =>
    ((measurable_pi_apply t).comp (N20_0.measurable_planeη.comp (measurable_pi_apply i))).add_const _
  have hgood : ∀ᵐ h ∂plaw (sd k), ∀ n, γ h 0 n ∈ N22_1Fin.Good := by
    filter_upwards [hS' 0, ae_ray hk hF θ (zq z q 0)] with h ⟨j, hj⟩ hn n
    show S 0 h n ∈ _
    rw [hj]; exact hn.good_seq j n
  have hlive : ∀ T, ∀ᵐ h ∂plaw (sd k), Ray.live V (γ h 0) T := fun T => by
    filter_upwards [hS' 0, ae_ray hk hF θ (zq z q 0)] with h ⟨j, hj⟩ hn
    have h2 : T ∈ N25_6Fin.Alive (around ⊤ (zq z q 0)) (γ h 0) := by
      show T ∈ N25_6Fin.Alive (around ⊤ (zq z q 0)) (S 0 h)
      rw [hj, hn.alive]; trivial
    exact h2
  have key : ∀ (T₀ : ℚ) (m i₀ : ℕ) (e : Side), ∀ᵐ h ∂plaw (sd k),
      let H := Ray.history V (γ h 0) T₀
      let s := ft (q m) T₀ (ζ i₀ H)
      let i := fun n => sel (q m) T₀ (zq z q) (ζ i₀ H) n
      let a := fun j => Passage.ray ⊤ (zq z q j) (γ h j) k θ
      s < T₀ → (a 0).isolatedIn ((a 0).I ∩ Iic (T₀ : ℝ)) s → (a 0).pos s ≠ zq z q 0 →
        Function.Injective (zq z q ∘ i) → (∀ n, i n ≠ 0) → (a 0).approaching s e (zq z q ∘ i) →
        ∀ O ∈ 𝓝 ((a 0).pos s), ∃ᶠ n in atTop, (a 0).trial (a (i n)) k e T₀ O := by
    intro T₀ m i₀ e
    have hind : Ray.individual V (plaw (sd k)) (fun h => γ h 0) (fun _ => (T₀ : ℝ)) :=
      ⟨⟨aemeasurable_const, fun t => ⟨{_h | (T₀ : ℝ) ≤ t}, MeasurableSet.const _,
        ae_of_all _ fun _ => Iff.rfl⟩⟩, hlive T₀⟩
    have hrec : Recovers (plaw (sd k)) (Ray.markedRecord V (fun h => γ h 0) (fun _ => (T₀ : ℝ)))
        (fun h => (ft (q m) T₀ (ζ i₀ (Ray.history V (γ h 0) T₀)),
          fun n => sel (q m) T₀ (zq z q) (ζ i₀ (Ray.history V (γ h 0) T₀)) n)) := by
      refine ⟨?_, fun y => (ft (q m) T₀ (ζ i₀ y.2), fun n => sel (q m) T₀ (zq z q) (ζ i₀ y.2) n),
        ?_, ae_of_all _ fun _ => rfl⟩
      · refine aemeasurable_const.prodMk ?_
        rw [hV]
        exact aemeasurable_history (X := fun h => γ h 0) (hSm 0) hgood _
      · refine Measurable.prodMk ((measurable_ft _ _).comp ((hζ i₀).comp measurable_snd)) ?_
        exact measurable_pi_iff.2 fun n =>
          (measurable_sel _ _ _ n).comp ((hζ i₀).comp measurable_snd)
    have h2 := hshr (fun _ => (T₀ : ℝ)) (fun h => ft (q m) T₀ (ζ i₀ (Ray.history V (γ h 0) T₀)))
      (fun h n => sel (q m) T₀ (zq z q) (ζ i₀ (Ray.history V (γ h 0) T₀)) n) e hind hrec
    filter_upwards [h2] with h h3 H s i a h4 h5 h6 h7 h8 h9
    exact h3 h4 h5 h6 h7 h8 h9
  have key' : ∀ᵐ h ∂plaw (sd k), ∀ (T₀ : ℚ) (m i₀ : ℕ) (e : Side),
      let H := Ray.history V (γ h 0) T₀
      let s := ft (q m) T₀ (ζ i₀ H)
      let i := fun n => sel (q m) T₀ (zq z q) (ζ i₀ H) n
      let a := fun j => Passage.ray ⊤ (zq z q j) (γ h j) k θ
      s < T₀ → (a 0).isolatedIn ((a 0).I ∩ Iic (T₀ : ℝ)) s → (a 0).pos s ≠ zq z q 0 →
        Function.Injective (zq z q ∘ i) → (∀ n, i n ≠ 0) → (a 0).approaching s e (zq z q ∘ i) →
        ∀ O ∈ 𝓝 ((a 0).pos s), ∃ᶠ n in atTop, (a 0).trial (a (i n)) k e T₀ O := by
    rw [ae_all_iff]; intro T₀
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro i₀
    have : ∀ᵐ h ∂plaw (sd k), ∀ b : Bool, _ := ae_all_iff.2 fun b =>
      key T₀ m i₀ (if b then .left else .right)
    filter_upwards [this] with h h2 e
    cases e
    · exact h2 true
    · exact h2 false
  have hloc : ∀ᵐ h ∂plaw (sd k), ∀ j s t,
      (Passage.fromRay ⊤ (zq z q 0) (S 0 h) (sd k) θ 0).freshAt
        (Passage.fromRay ⊤ (zq z q j) (S j h) (sd k) θ 0) s t →
        ∃ (O : Window) (H : Fld O), LocalRule k (fun _ => univ) H
          (Passage.fromRay ⊤ (zq z q 0) (S 0 h) (sd k) θ 0)
          (Passage.fromRay ⊤ (zq z q j) (S j h) (sd k) θ 0) s t :=
    ae_all_iff.2 fun j => ae_fresh_local h27 hk hF θ (hS 0) (hS' 0) (hS j) (hS' j)
  have hn' : ∀ᵐ h ∂plaw (sd k), ∀ n, Nice (ray F θ (zq z q n) h) :=
    ae_all_iff.2 fun n => ae_ray hk hF θ (zq z q n)
  filter_upwards [key', hloc, ae_all_iff.2 hS', hn'] with h K L J N T₀ m hb O₀ hO₀
  set x := ln F θ z h with hxdef
  have hx : Ridge x z := (N 0).ridge z
  obtain ⟨j₀, hj₀⟩ := J 0
  have hfx : Fine (around ⊤ (zq z q 0)) (S 0 h) := hj₀ ▸ (N 0).fine j₀ (zq z q 0)
  have halive : ∀ r, r ∈ N25_6Fin.Alive (around ⊤ (zq z q 0)) (S 0 h) := fun r => by
    rw [hj₀, (N 0).alive]; trivial
  obtain ⟨i₀, hi₀⟩ := (N 0).exit_unbounded T₀
  have hval : ∀ v : ℚ, (v : ℝ) < T₀ → ζ i₀ (Ray.history V (γ h 0) T₀) v = x v := fun v hv => by
    have e1 : ζ i₀ (Ray.history V (γ h 0) T₀) v = (S 0 h i₀).η (min T₀ v) + z := rfl
    rw [e1, hj₀, min_eq_right hv.le]
    show (ray F θ (zq z q 0) h).η (min ((ray F θ (zq z q 0) h).exitTime (exhauster ⊤ i₀)) v) + z = _
    rw [min_eq_right (hv.trans (hi₀ i₀ le_rfl)).le]
    rfl
  obtain ⟨f, hf⟩ := exists_flat (hx.arc (ft (q m) T₀ x))
  obtain ⟨e, he⟩ := one_side (c := zq z q) hx hqd (fun _ => rfl) hb hf
  have h3 := K T₀ m i₀ e
  simp only [ft_congr hval, sel_congr hval] at h3
  have hpos : (Passage.ray ⊤ (zq z q 0) (γ h 0) k θ).pos = x := by
    show (Passage.fromRay ⊤ (zq z q 0) (S 0 h) (sd k) θ 0).pos = x
    rw [hj₀]; exact funext (N 0).pos_eq
  have hI : (Passage.ray ⊤ (zq z q 0) (γ h 0) k θ).I = univ := eq_univ_of_forall halive
  have hmono := sel_strictMono (c := zq z q) hx hqd (fun _ => rfl) hb
  have hge : ∀ n, 1 ≤ sel (q m) T₀ (zq z q) x n := fun n =>
    (sel_cand (c := zq z q) hx hqd (fun _ => rfl) hb n).1.1
  have hp1 : (Passage.ray ⊤ (zq z q 0) (γ h 0) k θ).isolatedIn
      ((Passage.ray ⊤ (zq z q 0) (γ h 0) k θ).I ∩ Iic (T₀ : ℝ)) (ft (q m) T₀ x) := by
    refine ⟨hfx.isPath.arc _ (halive _), ?_, ?_⟩
    · rw [hI]; exact ⟨trivial, hb.lt.le⟩
    · rw [hI, univ_inter, hpos]; exact hb.iso
  have hp3 : Function.Injective (zq z q ∘ fun n => sel (q m) T₀ (zq z q) x n) := fun a b hab => by
    obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le' (hge a)
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' (hge b)
    simp only [Function.comp, ha', hb'] at hab
    have : a' = b' := hqi hab
    exact hmono.injective (by rw [ha', hb', this])
  have hp5 : (Passage.ray ⊤ (zq z q 0) (γ h 0) k θ).approaching (ft (q m) T₀ x) e
      (zq z q ∘ fun n => sel (q m) T₀ (zq z q) x n) := by
    refine ⟨?_, f, ?_, he⟩
    · rw [hpos]; exact sel_tendsto (c := zq z q) hx hqd (fun _ => rfl) hb
    · obtain ⟨g1, g2, W, hW, g3, g4⟩ := hf
      refine ⟨g1, ?_, W, hW, ?_, ?_⟩
      · rw [hpos]; exact g2
      · rw [hpos]; exact g3
      · rw [hpos]; exact g4
  obtain ⟨n, s', t, ⟨-, hsT, hi1, hfb, hpe, -⟩, hO, hsg, -⟩ := (h3 hb.lt hp1
    (by rw [hpos]; exact hb.ne) hp3 (fun n => by have := hge n; omega) hp5 O₀ (by rw [hpos]; exact hO₀)).exists
  have hdn := (sel_cand (c := zq z q) hx hqd (fun _ => rfl) hb n).1.2.1
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (hge n)
  rw [hl] at hfb hpe hsg hO hdn
  have hfresh : (Passage.fromRay ⊤ (zq z q 0) (S 0 h) (sd k) θ 0).freshAt
      (Passage.fromRay ⊤ (zq z q (l + 1)) (S (l + 1) h) (sd k) θ 0) s' t := by
    refine ⟨⟨hi1.1, ⟨halive _, mem_Iic.2 le_rfl⟩, fun W hW hcl => hi1.2.2 W hW (closure_mono ?_ hcl)⟩, hfb, hpe⟩
    refine image_mono fun a ha => ⟨⟨ha.1.1, ?_⟩, ha.2⟩
    exact le_trans (show a ≤ s' from ha.1.2) hsT.le
  obtain ⟨O, H, hrule⟩ := L (l + 1) s' t hfresh
  obtain ⟨j₁, hj₁⟩ := J (l + 1)
  have hfy : Fine (around ⊤ (zq z q (l + 1))) (S (l + 1) h) := hj₁ ▸ (N (l + 1)).fine j₁ _
  have hta : t ∈ N25_6Fin.Alive (around ⊤ (zq z q (l + 1))) (S (l + 1) h) := by
    rw [hj₁, (N (l + 1)).alive]; trivial
  have hco := co_of_trial hfx.isPath hfy.isPath (halive s') hta hsg hrule
  have hpos' : (Passage.fromRay ⊤ (zq z q (l + 1)) (S (l + 1) h) (sd k) θ 0).pos =
      ln F θ (q l) h := by
    rw [hj₁]; exact funext (N (l + 1)).pos_eq
  have hpos0 : (Passage.fromRay ⊤ (zq z q 0) (S 0 h) (sd k) θ 0).pos = x := hpos
  rw [hpos0, hpos'] at hco
  refine ⟨l, hdn, s', t, hsT, hco, fun r hr => hO (subset_closure ⟨r, ⟨?_, hr⟩, ?_⟩)⟩
  · show r ∈ N25_6Fin.Alive (around ⊤ (zq z q (l + 1))) (S (l + 1) h)
    rw [hj₁, (N (l + 1)).alive]; trivial
  · exact congrFun hpos' r

/-- An injective enumeration of the dyadic points. -/
theorem exists_enum_inj : ∃ q : ℕ → ℂ, Function.Injective q ∧ range q = dy := by
  have hc : dy.Countable := by
    obtain ⟨q, hq⟩ := N31_2Fin.exists_enum
    rw [← hq]; exact countable_range _
  have hi : dy.Infinite := by
    have hinj : Function.Injective fun n : ℕ => (n : ℂ) := Nat.cast_injective
    refine (infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨trivial, 0, n, 0, by simp⟩
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := dy)
  refine ⟨fun n => e n, Subtype.val_injective.comp e.injective, ?_⟩
  rw [range_comp' Subtype.val e, e.surjective.range_eq, image_univ, Subtype.range_coe]

/-- **Step 1: both sides of a ray.** -/
theorem forkStep : ForkStep := by
  intro k hk F hF θ z
  have h27 : N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  have hG : PlaneGraph (sd k) := (graph28_3 h27 h28 hk).1
  obtain ⟨q, hqi, hqr⟩ := exists_enum_inj
  have hqd : DenseRange q := by
    intro p
    rw [hqr]; exact N31_3Fin.dyadic_dense ⊤ trivial
  have hn : ∀ᵐ h ∂plaw (sd k), ∀ l, Nice (ray F θ (q l) h) := ae_all_iff.2 fun l => ae_ray hk hF θ (q l)
  have hc : ∀ᵐ h ∂plaw (sd k), ∀ l, ∀ s t, ln F θ z h s = ln F θ (q l) h t → CR (ln F θ z h) (ln F θ (q l) h) s t :=
    ae_all_iff.2 fun l => (ae_contact h27 h28 hk hG hF θ z (q l)).mono fun h hh s t hst => (hh s t hst).1
  filter_upwards [ae_land (@IGBlueprint.n27_1) h27 hk hF θ z hqi hqd, ae_ray hk hF θ z, hn, hc] with h K N0 N C
  intro s₀ hsim f hf O hO d
  set x := ln F θ z h with hxd
  have hx : Ridge x z := N0.ridge z
  obtain ⟨T, hT, -⟩ := exists_rat_btwn (show s₀ < s₀ + 1 by linarith)
  have hiso : Iso x T s₀ := fun V hV hcl => hsim V hV (closure_mono (image_mono fun r hr => hr.2) hcl)
  obtain ⟨ρ, hρ, hside⟩ := ball_side hx hT hf
  obtain ⟨ρ', hρ', hρO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨m, hb, hm, hme⟩ := exists_base_side hx hqd hT hiso hf d (ρ₀ := min ρ ρ' / 2) (by positivity)
  set a := q m
  have hds : ds a T x < min ρ ρ' / 2 := by
    refine (hb.le s₀ hT.le).trans_lt ?_
    rw [dist_comm]; exact hm
  have hsub : Metric.ball a (ds a T x) ⊆ Metric.ball (x s₀) (min ρ ρ') := Metric.ball_subset_ball' (by linarith)
  have hft : x (ft a T x) ∈ Metric.ball (x s₀) (min ρ ρ') := by
    have h1 := dist_triangle (x (ft a T x)) a (x s₀)
    rw [hb.dist_eq] at h1
    exact Metric.mem_ball.2 (by linarith)
  have hO' : O ∈ 𝓝 (x (ft a T x)) :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_right _ _) hft)) hρO
  obtain ⟨l, hl, s, t, -, hco, hlO⟩ := K T m hb O hO'
  have hlb : q l ∈ Metric.ball a (ds a T x) := hl
  refine ⟨q l, hqr ▸ mem_range_self l, hρO (Metric.ball_subset_ball (min_le_right _ _) (hsub hlb)), ?_, s, t, ?_, hlO⟩
  · exact hside a _ d hme hb.pos hb.le (hsub.trans (Metric.ball_subset_ball (min_le_left _ _))) _ hlb
  · exact mat_of_rule hx ((N l).ridge _) (C l) hco

end IGBlueprint.Lib.N31_7Fin
