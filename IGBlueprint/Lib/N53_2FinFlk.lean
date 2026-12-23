import IGBlueprint.Lib.N53_2FinRaw
import InteractingSLE.Spec.Supplement.WalkTchTrans

/-!
# Node 53.2: the flanks, and the joint between the flanks of two consecutive translates

`Flank`: a conformal map `F` of the half-plane into the domain between the two lines, which continues to the segment `[s₀, s₁]` with values in the past `T`,
from the left foot to the right foot. `Flank.fun_ae`: its boundary function `a`. `Flank.jt`: the data `Jt` of the joint between the right foot of `P` and
the left foot of `deck 1 ∘ A`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lift)
open IGBlueprint.Lib.N29_5Fin (Diam pk pk_mem continuous_pk pk_injective lineArc lt Below Gap deck_zero_comp)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- The flank of the cut in the cell. -/
structure Flank (U : Window) (A P : ℝ → ℂ) (T : Set ℂ) (l h : ℝ) (F : ℂ → ℂ) (Fb : ℝ → ℂ) (s₀ s₁ : ℝ) : Prop where
  lt : s₀ < s₁
  diff : DifferentiableOn ℂ F H
  inj : InjOn F H
  dom : ∀ z ∈ H, F z ∈ Om U
  up : ∀ z ∈ H, F z ∈ upSet A
  down : ∀ z ∈ H, F z ∈ downSet P
  tend : ∀ t ∈ Icc s₀ s₁, Tendsto F (𝓝[H] (t : ℂ)) (𝓝 (Fb t))
  mem : ∀ t ∈ Icc s₀ s₁, Fb t ∈ T
  left : Fb s₀ = A l
  right : Fb s₁ = P h
  nearA : ∀ ρ > 0, ∀ᶠ u in 𝓝[<] l, A u ∈ closure (F '' (H ∩ ball (s₀ : ℂ) ρ))
  nearP : ∀ ρ > 0, ∀ᶠ t in 𝓝[<] h, P t ∈ closure (F '' (H ∩ ball (s₁ : ℂ) ρ))

/-- The boundary function of a flank. -/
structure Bdf (f : SphereMap) (s : ℝ) (F : ℂ → ℂ) (Fb : ℝ → ℂ) (s₀ s₁ : ℝ) (a : ℝ → ℝ) : Prop where
  mono : StrictMonoOn a (Icc s₀ s₁)
  cont : ContinuousOn a (Icc s₀ s₁)
  tend : ∀ t ∈ Icc s₀ s₁, Tendsto (psi f s ∘ F) (𝓝[H] (t : ℂ)) (𝓝 (a t : ℂ))
  val : ∀ t ∈ Icc s₀ s₁, imp f s (a t) = pt (pk (Fb t))

variable {U : Window} {f : SphereMap} {s : ℝ} {A P : ℝ → ℂ} {T : Set ℂ} {l h : ℝ} {F : ℂ → ℂ} {Fb : ℝ → ℂ} {s₀ s₁ : ℝ}

theorem flank_acc (hF : ContinuousOn F H) (hU : ∀ z ∈ H, F z ∈ Om U) {t : ℝ} {q : ℂ} (ht : Tendsto F (𝓝[H] (t : ℂ)) (𝓝 q)) :
    Acc U (map F (𝓝[H] (t : ℂ))) (pk q) where
  ne := by have := half_neBot t; infer_instance
  tend := tendsto_map'_iff.2 ((continuous_pk.tendsto _).comp ht)
  conn := fun A hA => by
    obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (show F ⁻¹' A ∈ 𝓝[H] (t : ℂ) from hA)
    refine ⟨_, image_mem_map (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ hρ))), ?_,
      (half_conn t ρ).image _ (hF.mono inter_subset_left)⟩
    rintro _ ⟨z, hz, rfl⟩; exact h1 ⟨hz.2, hz.1⟩
  dom := Filter.mem_of_superset (image_mem_map self_mem_nhdsWithin) (by rintro _ ⟨z, hz, rfl⟩; exact hU z hz)

theorem strict_ends {a : ℝ → ℝ} {s₀ s₁ : ℝ} (h1 : StrictMonoOn a (Ioo s₀ s₁)) (h2 : ContinuousOn a (Icc s₀ s₁)) :
    StrictMonoOn a (Icc s₀ s₁) := by
  intro x hx y hy hxy
  have h01 : s₀ < s₁ := hx.1.trans_lt (hxy.trans_le hy.2)
  have hsub : Ioo x y ⊆ Ioo s₀ s₁ := Ioo_subset_Ioo hx.1 hy.2
  have hcx : Tendsto a (𝓝[Ioo x y] x) (𝓝 (a x)) := (h2 x hx).tendsto.mono_left (nhdsWithin_mono _ (hsub.trans Ioo_subset_Icc_self))
  have hcy : Tendsto a (𝓝[Ioo x y] y) (𝓝 (a y)) := (h2 y hy).tendsto.mono_left (nhdsWithin_mono _ (hsub.trans Ioo_subset_Icc_self))
  have n1 : (𝓝[Ioo x y] x).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hxy]; infer_instance
  have n2 : (𝓝[Ioo x y] y).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hxy]; infer_instance
  set c := x + (y - x) / 3 with hc
  set d := x + 2 * (y - x) / 3 with hd
  have c1 : c ∈ Ioo x y := ⟨by linarith, by linarith⟩
  have d1 : d ∈ Ioo x y := ⟨by linarith, by linarith⟩
  have e1 : a x ≤ a c := le_of_tendsto hcx (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds c1.1)] with z z1 z2 using (h1 (hsub z1) (hsub c1) z2).le)
  have e2 : a d ≤ a y := ge_of_tendsto hcy (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds d1.2)] with z z1 z2 using (h1 (hsub d1) (hsub z1) z2).le)
  linarith [h1 (hsub c1) (hsub d1) (by linarith)]

/-- **The boundary function of the flank.** -/
theorem Flank.exists_bdf (k : Flank U A P T l h F Fb s₀ s₁) (hc : Chart U s f) (hE : ∀ z ∈ T, z ∉ Om U) : ∃ a, Bdf f s F Fb s₀ s₁ a := by
  have hlim := fun t (ht : t ∈ Icc s₀ s₁) => (flank_acc k.diff.continuousOn k.dom (k.tend t ht)).lim hc (pk_Pk _) (out_pt (hE _ (k.mem t ht)))
  choose! a h1 h2 h3 using hlim
  have h4 : ContinuousOn a (Icc s₀ s₁) := by
    refine limit_cont (F := fun t : ℝ => map F (𝓝[H] (t : ℂ))) (fun t _ => ?_) h1 fun t _ V hV => ?_
    · have := half_neBot t; infer_instance
    · obtain ⟨W, w1, w2, w3⟩ := mem_nhdsWithin.1 (show F ⁻¹' V ∈ 𝓝[H] (t : ℂ) from hV)
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (w1.mem_nhds w2)] with t' ht'
      exact mem_nhdsWithin.2 ⟨W, w1, ht', w3⟩
  have h5 : StrictMonoOn a (Ioo s₀ s₁) := by
    have e1 : (s₀ + s₁) / 2 - (s₁ - s₀) / 2 = s₀ := by ring
    have e2 : (s₀ + s₁) / 2 + (s₁ - s₀) / 2 = s₁ := by ring
    have := (InteractingSLE.Theorem14.WalkTch.strictMonoOn_of_tendsto_real (T := psi f s ∘ F) (x₀ := (s₀ + s₁) / 2) (δ := (s₁ - s₀) / 2)
      (((psi_diff hc).comp k.diff k.dom).mono inter_subset_left) (fun z hz => psi_mem hc (k.dom z hz.1))
      (((psi_inj hc).comp k.inj k.dom).mono inter_subset_left) (m := a) (by
        rw [e1, e2]; exact fun x hx => tendsto_map'_iff.1 (h1 x (Ioo_subset_Icc_self hx)))).1
    rwa [e1, e2] at this
  exact ⟨a, strict_ends h5 h4, h4, fun t ht => tendsto_map'_iff.1 (h1 t ht), h3⟩

theorem deck_cont (n : ℤ) : Continuous (deck n) := by unfold deck; fun_prop

/-- **The joint between two consecutive translates.** -/
theorem Flank.jt (k : Flank U A P T l h F Fb s₀ s₁) (R : Raw A P T l h) (hc : Chart U s f) (hd : Dom U (Ex T)) {a : ℝ → ℝ} (ha : Bdf f s F Fb s₀ s₁ a) :
    Jt U f s (Ex T) P (deck 1 ∘ A) F (deck 1 ∘ F) s₁ s₀ h l (a s₁) (a s₀ + 2 * π) := by
  have hside : ∀ z, (deck 1 z ∈ upSet (deck 1 ∘ A) ↔ z ∈ upSet A) ∧ (deck 1 z ∈ downSet (deck 1 ∘ A) ↔ z ∈ downSet A) := fun z => by
    have := N29_5Fin.side_deck R.hA 0 1 z; rwa [zero_add, deck_zero_comp] at this
  have hinE : ∀ (n m : ℤ) z, deck n (deck m z) ∈ T ↔ deck (n + m) z ∈ T := fun n m z => by rw [N29_5Fin.deck_add]
  have hsh : ∀ t ∈ Icc s₀ s₁, Tendsto (psi f s ∘ (deck 1 ∘ F)) (𝓝[H] (t : ℂ)) (𝓝 ((a t + 2 * π : ℝ) : ℂ)) := fun t ht => by
    have h1 : Tendsto (fun z => psi f s (F z) + 2 * π) (𝓝[H] (t : ℂ)) (𝓝 ((a t : ℂ) + 2 * π)) := (ha.tend t ht).add_const _
    push_cast
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    show _ = psi f s (deck 1 (F z))
    rw [psi_deck hc (k.dom z hz)]; simp
  have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, k.lt.le⟩
  have hs1 : s₁ ∈ Icc s₀ s₁ := ⟨k.lt.le, le_rfl⟩
  exact {
    ch := hc
    dom := hd
    hP := R.hP
    hB := R.lA 1
    below := R.PB
    kR := ⟨k.diff.continuousOn, fun z hz => ⟨k.down z hz, k.dom z hz⟩, by rw [← k.right]; exact k.tend s₁ hs1, ha.tend s₁ hs1, k.nearP⟩
    kL := ⟨(deck_cont 1).comp_continuousOn k.diff.continuousOn, fun z hz => ⟨(hside _).1.2 (k.up z hz), (deck_mem 1).2 (k.dom z hz)⟩,
      by show Tendsto _ _ (𝓝 (deck 1 (A l))); rw [← k.left]; exact ((deck_cont 1).tendsto _).comp (k.tend s₀ hs0), hsh s₀ hs0, fun ρ hρ => by
        filter_upwards [k.nearA ρ hρ] with u hu
        rw [image_comp]; exact image_closure_subset_closure_image (deck_cont 1) (mem_image_of_mem _ hu)⟩
    gap := fun z hz => R.gap_off hz
    memP := fun t ht => ⟨0, by rw [deck_zero']; exact (R.memP t).2 ht⟩
    memB := fun u hu => ⟨-1, by show deck (-1) (deck 1 (A u)) ∈ T; rw [hinE, show (-1 : ℤ) + 1 = 0 by ring, deck_zero']; exact (R.memA u).2 hu⟩
    offP := by
      have h1 : ∀ᶠ t in 𝓝 h, ∀ n ∈ {n : ℤ | 1 ≤ n}, deck n (P t) ∉ T :=
        R.hP.cont.continuousAt.eventually (R.loc _ fun n hn hT => R.footP (R.P_pos hn hT))
      have h2 : ∀ᶠ t in 𝓝 h, ∀ n ∈ {n : ℤ | n ≤ -2}, deck n (P t) ∈ T → ∃ u, l ≤ u ∧ P t = deck 1 (A u) := by
        by_cases hx : ∃ n ∈ {n : ℤ | n ≤ -2}, deck n (P h) ∈ T
        · obtain ⟨n, hn, hT⟩ := hx
          have hn : n ≤ -2 := hn
          obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = -m := ⟨-n, by ring⟩
          obtain ⟨u', a1, a2⟩ := R.P_neg (by omega) hT
          obtain ⟨u₀, a3, a4⟩ := R.fwd' (by omega) a2 le_rfl a1
          have a5 : A u₀ = deck (m - 1) (A u') := deck_inj 1 (by rw [← a4, a2, N29_5Fin.deck_add]; congr 1; ring)
          obtain ⟨t₁, a6⟩ := mid R.hA R.hP (R.lA (m - 1)) R.AP (R.PA (by omega)) ⟨u₀, rfl⟩ ⟨u', a5.symm⟩
          have a7 : l < u₀ := lt_of_le_of_ne a3 fun e => R.footA ⟨t₁, by rw [a6, e]⟩
          -- near the foot the contacts have times near `u₀`
          obtain ⟨V, hV, hV'⟩ := line_near (R.lA 1) u₀ (Ioi_mem_nhds a7)
          have hV2 : V ∈ 𝓝 (P h) := by rw [a4]; exact hV
          filter_upwards [R.hP.cont.continuousAt.preimage_mem_nhds hV2] with t ht n hn hT
          have hn : n ≤ -2 := hn
          obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = -m := ⟨-n, by ring⟩
          obtain ⟨u, b1, b2⟩ := R.P_neg (by omega) hT
          obtain ⟨u₂, b3⟩ := mid R.hP (R.lA 1) (R.lA m) R.PB (R.AA (by omega)) ⟨t, rfl⟩ ⟨u, b2.symm⟩
          exact ⟨u₂, (show l < u₂ from hV' u₂ (by rw [b3]; exact ht)).le, b3.symm⟩
        · filter_upwards [R.hP.cont.continuousAt.eventually (R.loc {n : ℤ | n ≤ -2} (z₀ := P h) fun n hn hT => hx ⟨n, hn, hT⟩)] with t ht n hn hT
          exact absurd hT (ht n hn)
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with t a1 a2 a3 a4
      obtain ⟨n, hn⟩ := a4
      rcases lt_trichotomy n 0 with h0 | rfl | h0
      · rcases eq_or_ne n (-1) with rfl | h0'
        · exact R.P_neg le_rfl hn
        · exact a2 n (show n ≤ -2 by omega) hn
      · rw [deck_zero'] at hn
        exact absurd ((R.memP t).1 hn) (not_le.2 a3)
      · exact absurd hn (a1 n (show 1 ≤ n by omega))
    offB := by
      have h1 : ∀ᶠ u in 𝓝 l, ∀ n ∈ {n : ℤ | n ≤ -1}, deck n (A u) ∉ T :=
        R.hA.cont.continuousAt.eventually (R.loc _ fun n hn hT => by
          have hn : n ≤ -1 := hn
          obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = -m := ⟨-n, by ring⟩
          exact R.footA (R.B_neg (by omega) hT))
      have h2 : ∀ᶠ u in 𝓝 l, ∀ n ∈ {n : ℤ | 2 ≤ n}, deck n (A u) ∈ T → ∃ t, h ≤ t ∧ P t = deck 1 (A u) := by
        by_cases hx : ∃ n ∈ {n : ℤ | 2 ≤ n}, deck n (A l) ∈ T
        · obtain ⟨n, hn, hT⟩ := hx
          have hn : 2 ≤ n := hn
          obtain ⟨t', a1, a2⟩ := R.B_pos (by omega) hT
          obtain ⟨t₀, a3, a4⟩ := R.bwd' (by omega) a2 a1 le_rfl
          have a5 : deck (1 - n) (P t') = P t₀ := by rw [a2, a4, N29_5Fin.deck_add]; congr 1; ring
          obtain ⟨u₁, a6⟩ := mid (R.lP (1 - n)) R.hA R.hP (R.nPA (by omega)) R.AP ⟨t', a5⟩ ⟨t₀, rfl⟩
          have a7 : h < t₀ := lt_of_le_of_ne a3 fun e => R.footP ⟨u₁, by rw [a6, e]⟩
          obtain ⟨V, hV, hV'⟩ := line_near R.hP t₀ (Ioi_mem_nhds a7)
          have hV2 : V ∈ 𝓝 ((deck 1 ∘ A) l) := by rw [show (deck 1 ∘ A) l = P t₀ from a4.symm]; exact hV
          filter_upwards [(R.lA 1).cont.continuousAt.preimage_mem_nhds hV2] with u hu n hn hT
          have hn : 2 ≤ n := hn
          obtain ⟨t, b1, b2⟩ := R.B_pos (by omega) hT
          have b3 : deck (1 - n) (P t) = deck 1 (A u) := by rw [b2, N29_5Fin.deck_add]; congr 1; ring
          have b4 : Below (deck (1 - n) ∘ P) P := (R.nPA (by omega)).trans R.AP
          obtain ⟨t₂, b5⟩ := mid (R.lP (1 - n)) R.hP (R.lA 1) b4 R.PB ⟨t, b3⟩ ⟨u, rfl⟩
          exact ⟨t₂, (show h < t₂ from hV' t₂ (by rw [b5]; exact hu)).le, b5⟩
        · filter_upwards [R.hA.cont.continuousAt.eventually (R.loc {n : ℤ | 2 ≤ n} (z₀ := A l) fun n hn hT => hx ⟨n, hn, hT⟩)] with u hu n hn hT
          exact absurd hT (hu n hn)
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with u a1 a2 a3 a4
      obtain ⟨n, hn⟩ := a4
      have hn : deck n (deck 1 (A u)) ∈ T := hn
      rw [hinE] at hn
      rcases lt_trichotomy (n + 1) 0 with h0 | h0 | h0
      · exact absurd hn (a1 (n + 1) (show n + 1 ≤ -1 by omega))
      · rw [h0, deck_zero'] at hn
        exact absurd ((R.memA u).1 hn) (not_le.2 a3)
      · rcases eq_or_ne (n + 1) 1 with h0' | h0'
        · rw [h0'] at hn; exact R.B_pos le_rfl hn
        · exact a2 (n + 1) (show 2 ≤ n + 1 by omega) hn
    sideP := fun t ht hno => by
      have h1 := R.loc {n : ℤ | n ≤ -1} (z₀ := P t) fun n hn hT => by
        have hn : n ≤ -1 := hn
        obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = -m := ⟨-n, by ring⟩
        obtain ⟨u', a1, a2⟩ := R.P_neg (by omega) hT
        obtain ⟨u, a3, a4⟩ := R.fwd' (by omega) a2 ht a1
        exact hno u a3 a4
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z h2 h3
      rintro ⟨n, hn⟩
      rcases le_or_gt 0 n with h0 | h0
      · exact R.up_off h3 h0 hn
      · exact h2 n (show n ≤ -1 by omega) hn
    sideB := fun u hu hno => by
      have h1 := R.loc {n : ℤ | 0 ≤ n} (z₀ := deck 1 (A u)) fun n hn hT => by
        have hn : 0 ≤ n := hn
        rw [hinE] at hT
        obtain ⟨t', a1, a2⟩ := R.B_pos (by omega) hT
        obtain ⟨t, a3, a4⟩ := R.bwd' (by omega) a2 a1 hu
        exact hno t a3 a4
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z h2 h3
      rintro ⟨n, hn⟩
      rcases le_or_gt 0 n with h0 | h0
      · exact h2 n h0 hn
      · exact R.down_off h3 (by omega) hn
    flR := by
      filter_upwards [Ioo_mem_nhdsLT (ha.mono hs0 hs1 k.lt)] with x hx
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc k.lt.le ha.cont (Ioo_subset_Icc_self hx)
      have := half_neBot t
      exact ⟨map F (𝓝[H] (t : ℂ)), inferInstance, Filter.mem_of_superset (image_mem_map self_mem_nhdsWithin)
        (by rintro _ ⟨z, hz, rfl⟩; exact ⟨k.down z hz, k.dom z hz⟩), tendsto_map'_iff.2 (ha.tend t ht)⟩
    flL := by
      have h1 : a s₀ + 2 * π < a s₁ + 2 * π := by linarith [ha.mono hs0 hs1 k.lt]
      filter_upwards [Ioo_mem_nhdsGT h1] with x hx
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc k.lt.le ha.cont (show x - 2 * π ∈ Icc (a s₀) (a s₁) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have := half_neBot t
      refine ⟨map (deck 1 ∘ F) (𝓝[H] (t : ℂ)), inferInstance, Filter.mem_of_superset (image_mem_map self_mem_nhdsWithin)
        (by rintro _ ⟨z, hz, rfl⟩; exact ⟨(hside _).1.2 (k.up z hz), (deck_mem 1).2 (k.dom z hz)⟩), tendsto_map'_iff.2 ?_⟩
      have h2 := hsh t ht
      rwa [e, sub_add_cancel] at h2 }

end IGBlueprint.Lib.N53_2Fin
