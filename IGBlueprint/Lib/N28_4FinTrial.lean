import IGBlueprint.Lib.Stm27_1
import IGBlueprint.Lib.N28_4FinHist

/-!
# Node 28.4: each plane ray merges with a ray from a rational seed

`ae_merge_rational`: node 27.1 supplies, beside an isolated point of the ray stopped at a rational
time, a first landing with height difference zero; by the contact rule it is a merger.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- The frozen statement of node 27.1. -/
def Frozen27_1 : Prop := IGBlueprint.Lib.Stm.n27_1

/-- The rational points of the plane. -/
def qs (n : ℕ) : ℂ :=
  let p := (Denumerable.eqv (ℚ × ℚ)).symm n
  ⟨p.1, p.2⟩

theorem qs_injective : Function.Injective qs := fun m n h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [qs, Rat.cast_inj] at h1 h2
  exact (Denumerable.eqv (ℚ × ℚ)).symm.injective (Prod.ext h1 h2)

theorem qs_dense : DenseRange qs := by
  have h1 : DenseRange fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)) :=
    (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  have h2 : DenseRange (Complex.equivRealProdCLM.symm ∘ fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp h1
      Complex.equivRealProdCLM.symm.continuous
  have h3 : range qs = range (Complex.equivRealProdCLM.symm ∘
      fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) := by
    have e : qs = (Complex.equivRealProdCLM.symm ∘ fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) ∘
        (Denumerable.eqv (ℚ × ℚ)).symm := by
      funext n
      apply Complex.ext <;> simp [qs]
    rw [e, (Denumerable.eqv (ℚ × ℚ)).symm.surjective.range_comp]
  show Dense (range qs)
  rw [h3]; exact h2

/-- The receiver seed followed by the rational points. -/
def zs (z : ℂ) : ℕ → ℂ
  | 0 => z
  | n + 1 => qs n

section Congr

variable {a : ℂ} {T : ℝ} {c : ℕ → ℂ} {x y : ℝ → ℂ}

theorem ds_congr (h : ∀ q : ℚ, (q : ℝ) < T → y q = x q) : ds a T y = ds a T x := by
  unfold ds
  exact iInf_congr fun q => by rw [h q q.2]

theorem attn_congr (h : ∀ q : ℚ, (q : ℝ) < T → y q = x q) (q : ℚ) : attn a T y q ↔ attn a T x q := by
  unfold attn
  rw [ds_congr h]
  refine and_congr_right fun hq => forall_congr' fun n => exists_congr fun r =>
    and_congr_right fun hr => ?_
  rw [h r (lt_of_le_of_lt (by exact_mod_cast hr) hq)]

theorem ft_congr (h : ∀ q : ℚ, (q : ℝ) < T → y q = x q) : ft a T y = ft a T x := by
  unfold ft
  refine iInf_congr fun q => ?_
  by_cases hq : attn a T x q
  · rw [ite_eq_left hq, ite_eq_left ((attn_congr h q).2 hq)]
  · rw [ite_eq_right hq, ite_eq_right fun h' => hq ((attn_congr h q).1 h')]

theorem cand_congr (h : ∀ q : ℚ, (q : ℝ) < T → y q = x q) (n j : ℕ) :
    cand a T c y n j ↔ cand a T c x n j := by
  unfold cand
  rw [ds_congr h, ft_congr h]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun r =>
    and_congr_right fun hr => ?_
  rw [h r hr]

theorem sel_congr (h : ∀ q : ℚ, (q : ℝ) < T → y q = x q) (n : ℕ) :
    sel a T c y n = sel a T c x n := by
  induction n with
  | zero => simp only [sel, cand_congr h]
  | succ n ih => simp only [sel, cand_congr h, ih]

end Congr

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- A trial of zero height difference is a merger, by the local rule. -/
theorem co_of_trial {A B : Passage} {s t : ℝ} {e : Side} {O : Window} {H : Fld O}
    (ha : IsPath A) (hb : IsPath B) (hs : s ∈ A.I) (ht : t ∈ B.I)
    (hsg : A.signed B k s t e 0) (h : LocalRule k (fun _ => univ) H A B s t) :
    Co A.pos B.pos s t := by
  have hout : A.matchedOut B k s t → Co A.pos B.pos s t := fun ⟨u, hu, v, hv, h1, h2, h3⟩ =>
    (sameOut_iff ha hb hs ht).1 ⟨u, hu, v, hv, h1, h2, h3.1⟩
  by_cases hin : A.sameIn B s t
  · exact hout (h.1 hin).2
  · obtain ⟨-, -, h2, -⟩ := h.2.1 hin
    exact hout ((h2 e 0 hsg).2.2.2.1.1 (mul_zero _))

theorem ae_merge_rational (h1 : Frozen27_1) (h27 : Frozen27_5) (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∃ n s t, Co (ln F θ z h) (ln F θ (qs n) h) s t := by
  have hprob := isProb_plaw (good hk)
  choose S hSm hS hS' using fun n => exists_ray_sample hk hF θ (zs z n)
  let γ : PlaneField → ℕ → Ray := fun h n => S n h
  have hγ : Measurable γ := measurable_pi_iff.2 hSm
  have hfam : OrdinaryFamily (.plane (sd k).r) k (plaw (sd k)) (zs z) (fun _ => θ) id γ :=
    ⟨hk, fits_plane hk, hprob, ⟨aemeasurable_id, Measure.map_id⟩, hS,
      indep_graph (h := (id : PlaneField → PlaneField)) measurable_id hγ⟩
  have hshr := (h1 k hk).2 (.plane (sd k).r) (plaw (sd k)) (zs z) θ id γ hfam
  -- all choices of a rational time, a base point, a stage and a side
  let V := around (Background.plane (sd k).r).U (zs z 0)
  have hV : V = ⊤ := N25_1Fin.around_top rfl _
  let ζ : ℕ → Ray → ℝ → ℂ := fun i H t => (H i).η t + z
  have hζ : ∀ i, Measurable (ζ i) := fun i => measurable_pi_iff.2 fun t =>
    ((measurable_pi_apply t).comp (N20_0.measurable_planeη.comp (measurable_pi_apply i))).add_const _
  have hgood : ∀ᵐ h ∂plaw (sd k), ∀ n, γ h 0 n ∈ N22_1Fin.Good := by
    filter_upwards [hS' 0, ae_ray hk hF θ (zs z 0)] with h ⟨j, hj⟩ hn n
    show S 0 h n ∈ _
    rw [hj]; exact hn.good_seq j n
  have hlive : ∀ T, ∀ᵐ h ∂plaw (sd k), Ray.live V (γ h 0) T := fun T => by
    filter_upwards [hS' 0, ae_ray hk hF θ (zs z 0)] with h ⟨j, hj⟩ hn
    have h2 : T ∈ N25_6Fin.Alive (around ⊤ (zs z 0)) (γ h 0) := by
      show T ∈ N25_6Fin.Alive (around ⊤ (zs z 0)) (S 0 h)
      rw [hj, hn.alive]; trivial
    exact h2
  have key : ∀ (T₀ : ℚ) (m i₀ : ℕ) (e : Side), ∀ᵐ h ∂plaw (sd k),
      let H := Ray.history V (γ h 0) T₀
      let s := ft (qs m) T₀ (ζ i₀ H)
      let i := fun n => sel (qs m) T₀ (zs z) (ζ i₀ H) n
      let a := fun j => Passage.ray ⊤ (zs z j) (γ h j) k θ
      s < T₀ → (a 0).isolatedIn ((a 0).I ∩ Iic (T₀ : ℝ)) s → (a 0).pos s ≠ zs z 0 →
        Function.Injective (zs z ∘ i) → (∀ n, i n ≠ 0) → (a 0).approaching s e (zs z ∘ i) →
        ∃ n, (a 0).trial (a (i n)) k e T₀ univ := by
    intro T₀ m i₀ e
    have hind : Ray.individual V (plaw (sd k)) (fun h => γ h 0) (fun _ => (T₀ : ℝ)) :=
      ⟨⟨aemeasurable_const, fun t => ⟨{_h | (T₀ : ℝ) ≤ t}, MeasurableSet.const _,
        ae_of_all _ fun _ => Iff.rfl⟩⟩, hlive T₀⟩
    have hrec : Recovers (plaw (sd k)) (Ray.markedRecord V (fun h => γ h 0) (fun _ => (T₀ : ℝ)))
        (fun h => (ft (qs m) T₀ (ζ i₀ (Ray.history V (γ h 0) T₀)),
          fun n => sel (qs m) T₀ (zs z) (ζ i₀ (Ray.history V (γ h 0) T₀)) n)) := by
      refine ⟨?_, fun y => (ft (qs m) T₀ (ζ i₀ y.2), fun n => sel (qs m) T₀ (zs z) (ζ i₀ y.2) n),
        ?_, ae_of_all _ fun _ => rfl⟩
      · refine aemeasurable_const.prodMk ?_
        rw [hV]
        exact aemeasurable_history (X := fun h => γ h 0) (hSm 0) hgood _
      · refine Measurable.prodMk ((measurable_ft _ _).comp ((hζ i₀).comp measurable_snd)) ?_
        exact measurable_pi_iff.2 fun n =>
          (measurable_sel _ _ _ n).comp ((hζ i₀).comp measurable_snd)
    have h2 := hshr (fun _ => (T₀ : ℝ)) (fun h => ft (qs m) T₀ (ζ i₀ (Ray.history V (γ h 0) T₀)))
      (fun h n => sel (qs m) T₀ (zs z) (ζ i₀ (Ray.history V (γ h 0) T₀)) n) e hind hrec
    filter_upwards [h2] with h h3 H s i a h4 h5 h6 h7 h8 h9
    exact (h3 h4 h5 h6 h7 h8 h9 univ univ_mem).exists
  have key' : ∀ᵐ h ∂plaw (sd k), ∀ (T₀ : ℚ) (m i₀ : ℕ) (e : Side),
      let H := Ray.history V (γ h 0) T₀
      let s := ft (qs m) T₀ (ζ i₀ H)
      let i := fun n => sel (qs m) T₀ (zs z) (ζ i₀ H) n
      let a := fun j => Passage.ray ⊤ (zs z j) (γ h j) k θ
      s < T₀ → (a 0).isolatedIn ((a 0).I ∩ Iic (T₀ : ℝ)) s → (a 0).pos s ≠ zs z 0 →
        Function.Injective (zs z ∘ i) → (∀ n, i n ≠ 0) → (a 0).approaching s e (zs z ∘ i) →
        ∃ n, (a 0).trial (a (i n)) k e T₀ univ := by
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
      (Passage.fromRay ⊤ (zs z 0) (S 0 h) (sd k) θ 0).freshAt
        (Passage.fromRay ⊤ (zs z j) (S j h) (sd k) θ 0) s t →
        ∃ (O : Window) (H : Fld O), LocalRule k (fun _ => univ) H
          (Passage.fromRay ⊤ (zs z 0) (S 0 h) (sd k) θ 0)
          (Passage.fromRay ⊤ (zs z j) (S j h) (sd k) θ 0) s t :=
    ae_all_iff.2 fun j => ae_fresh_local h27 hk hF θ (hS 0) (hS' 0) (hS j) (hS' j)
  have hn' : ∀ᵐ h ∂plaw (sd k), ∀ n, Nice (ray F θ (zs z n) h) :=
    ae_all_iff.2 fun n => ae_ray hk hF θ (zs z n)
  filter_upwards [key', hloc, ae_all_iff.2 hS', hn'] with h K L J N
  set x := ln F θ z h with hxdef
  have hx : Ridge x z := (N 0).ridge z
  obtain ⟨j₀, hj₀⟩ := J 0
  have hfx : Fine (around ⊤ (zs z 0)) (S 0 h) := hj₀ ▸ (N 0).fine j₀ (zs z 0)
  have halive : ∀ r, r ∈ N25_6Fin.Alive (around ⊤ (zs z 0)) (S 0 h) := fun r => by
    rw [hj₀, (N 0).alive]; trivial
  -- an isolated point before a rational time
  obtain ⟨r, u, -, hru, -, hfr⟩ := hfx.exists_fresh (p := sd k) (θ := θ) (j := 0) (halive 1)
    (zero_lt_one)
  have hFr : Fr x r := by
    have := hfr.2.2 r ⟨le_rfl, hru.le⟩
    rw [hj₀] at this
    exact (N 0).fresh_iff.1 this
  obtain ⟨T, hT, hiso⟩ := iso_of_fr hx hFr
  obtain ⟨T₀, hT1, hT2⟩ := exists_rat_btwn hT
  obtain ⟨m, hb⟩ := exists_base hx qs_dense hT1 (iso_mono hiso hT2.le)
  obtain ⟨i₀, hi₀⟩ := (N 0).exit_unbounded T₀
  have hval : ∀ q : ℚ, (q : ℝ) < T₀ → ζ i₀ (Ray.history V (γ h 0) T₀) q = x q := fun q hq => by
    have e1 : ζ i₀ (Ray.history V (γ h 0) T₀) q = (S 0 h i₀).η (min T₀ q) + z := rfl
    rw [e1, hj₀, min_eq_right hq.le]
    show (ray F θ (zs z 0) h).η (min ((ray F θ (zs z 0) h).exitTime (exhauster ⊤ i₀)) q) + z = _
    rw [min_eq_right (hq.trans (hi₀ i₀ le_rfl)).le]
    rfl
  obtain ⟨f, hf⟩ := exists_flat (hx.arc (ft (qs m) T₀ x))
  obtain ⟨e, he⟩ := one_side (c := zs z) hx qs_dense (fun _ => rfl) hb hf
  have h3 := K T₀ m i₀ e
  simp only [ft_congr hval, sel_congr hval] at h3
  have hpos : (Passage.ray ⊤ (zs z 0) (γ h 0) k θ).pos = x := by
    show (Passage.fromRay ⊤ (zs z 0) (S 0 h) (sd k) θ 0).pos = x
    rw [hj₀]; exact funext (N 0).pos_eq
  have hI : (Passage.ray ⊤ (zs z 0) (γ h 0) k θ).I = univ := eq_univ_of_forall halive
  have hmono := sel_strictMono (c := zs z) hx qs_dense (fun _ => rfl) hb
  have hge : ∀ n, 1 ≤ sel (qs m) T₀ (zs z) x n := fun n =>
    (sel_cand (c := zs z) hx qs_dense (fun _ => rfl) hb n).1.1
  have hp1 : (Passage.ray ⊤ (zs z 0) (γ h 0) k θ).isolatedIn
      ((Passage.ray ⊤ (zs z 0) (γ h 0) k θ).I ∩ Iic (T₀ : ℝ)) (ft (qs m) T₀ x) := by
    refine ⟨hfx.isPath.arc _ (halive _), ?_, ?_⟩
    · rw [hI]; exact ⟨trivial, hb.lt.le⟩
    · rw [hI, univ_inter, hpos]; exact hb.iso
  have hp3 : Function.Injective (zs z ∘ fun n => sel (qs m) T₀ (zs z) x n) := fun a b hab => by
    obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le' (hge a)
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' (hge b)
    simp only [Function.comp, ha', hb'] at hab
    have : a' = b' := qs_injective hab
    exact hmono.injective (by rw [ha', hb', this])
  have hp5 : (Passage.ray ⊤ (zs z 0) (γ h 0) k θ).approaching (ft (qs m) T₀ x) e
      (zs z ∘ fun n => sel (qs m) T₀ (zs z) x n) := by
    refine ⟨?_, f, ?_, he⟩
    · rw [hpos]; exact sel_tendsto (c := zs z) hx qs_dense (fun _ => rfl) hb
    · obtain ⟨g1, g2, W, hW, g3, g4⟩ := hf
      refine ⟨g1, ?_, W, hW, ?_, ?_⟩
      · rw [hpos]; exact g2
      · rw [hpos]; exact g3
      · rw [hpos]; exact g4
  obtain ⟨n, s', t, ⟨-, hsT, hi1, hfb, hpe, -⟩, -, hsg, -⟩ := h3 hb.lt hp1
    (by rw [hpos]; exact hb.ne) hp3 (fun n => by have := hge n; omega) hp5
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (hge n)
  rw [hl] at hfb hpe hsg
  have hfresh : (Passage.fromRay ⊤ (zs z 0) (S 0 h) (sd k) θ 0).freshAt
      (Passage.fromRay ⊤ (zs z (l + 1)) (S (l + 1) h) (sd k) θ 0) s' t := by
    refine ⟨⟨hi1.1, ⟨halive _, mem_Iic.2 le_rfl⟩, fun W hW hcl => hi1.2.2 W hW (closure_mono ?_ hcl)⟩, hfb, hpe⟩
    refine image_mono fun a ha => ⟨⟨ha.1.1, ?_⟩, ha.2⟩
    exact le_trans (show a ≤ s' from ha.1.2) hsT.le
  obtain ⟨O, H, hrule⟩ := L (l + 1) s' t hfresh
  obtain ⟨j₁, hj₁⟩ := J (l + 1)
  have hfy : Fine (around ⊤ (zs z (l + 1))) (S (l + 1) h) := hj₁ ▸ (N (l + 1)).fine j₁ _
  have hta : t ∈ N25_6Fin.Alive (around ⊤ (zs z (l + 1))) (S (l + 1) h) := by
    rw [hj₁, (N (l + 1)).alive]; trivial
  have hco := co_of_trial hfx.isPath hfy.isPath (halive s') hta hsg hrule
  have hpos' : (Passage.fromRay ⊤ (zs z (l + 1)) (S (l + 1) h) (sd k) θ 0).pos =
      ln F θ (qs l) h := by
    rw [hj₁]; exact funext (N (l + 1)).pos_eq
  have hpos0 : (Passage.fromRay ⊤ (zs z 0) (S 0 h) (sd k) θ 0).pos = x := hpos
  rw [hpos0, hpos'] at hco
  exact ⟨l, s', t, hco⟩

end IGBlueprint.Lib.N28_4Fin
