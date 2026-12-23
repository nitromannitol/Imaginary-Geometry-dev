import IGBlueprint.Lib.N47_3FinJoi
import IGBlueprint.Lib.N47_3FinMrg
import IGBlueprint.Lib.N47_4FinDefs

/-!
# Node 47.4: curves with common tails

`reached_of_tail`: a list of tests which is reached by one simple curve is reached by every simple curve with the same tail, when the beginnings miss
the first test. `join_uniform`: a fixed path which starts like the limit `Xi` agrees with every limit `X` whose paths continue it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N43_4Fin
open IGBlueprint.Lib.N47_3Fin (cut_common run_part_one run_part_zero trace_part trace_zero_part image_glue Continues)

local notation "𝕀" => unitInterval

variable {X Y Z : Curve}

theorem part_nt (hY : Y.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : (Y.part a b).Nontrivial := by
  rw [Curve.Nontrivial, trace_part Y ha hab.le hb]
  exact ⟨_, ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, _, ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, fun e =>
    hab.ne (hY ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ e)⟩

/-- The piece of the tail after a point outside of the beginning. -/
theorem tail_from (hY : Y.Simple) {s t y : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (h : X.part s 1 = Y.part t 1)
    (hy : y ∈ Ico t 1) : ∃ x ∈ Ico s 1, X.run x = Y.run y ∧ X.part x 1 = Y.part y 1 ∧ X.part s x = Y.part t y := by
  obtain ⟨x, hx, h1, h2, h3⟩ := cut_common ht.2.le hs.2.le h (part_nt hY ht.1 ht.2 le_rfl) ⟨hy.1, hy.2.le⟩
  refine ⟨x, ⟨hx.1, hx.2.lt_of_ne fun e => hy.2.ne ?_⟩, h3, h2, h1⟩
  have h4 := congrArg Curve.finish h
  rw [run_part_one, run_part_one] at h4
  exact hY ⟨ht.1.trans hy.1, hy.2.le⟩ ⟨zero_le_one, le_rfl⟩ (by rw [← h3, e, h4])

theorem run_firstTime_mem {A : Set Sph} (hA : IsClosed A) {t : ℝ} (ht : t ∈ 𝕀) (h : Y.run t ∈ A) :
    Y.run (Y.firstTime A) ∈ A ∧ Y.firstTime A ∈ 𝕀 ∧ Y.firstTime A ≤ t ∧ ∀ s ∈ 𝕀, Y.run s ∈ A → Y.firstTime A ≤ s := by
  have hb : BddBelow (insert 1 {t ∈ 𝕀 | Y.run t ∈ A}) := ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩
  have hle : ∀ s ∈ 𝕀, Y.run s ∈ A → Y.firstTime A ≤ s := fun s hs h1 => csInf_le hb (Or.inr ⟨hs, h1⟩)
  refine ⟨N19_3Fin.run_first hA ht h, ⟨le_csInf ⟨1, Or.inl rfl⟩ ?_, csInf_le hb (Or.inl rfl)⟩, hle t ht h, hle⟩
  rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]

theorem firstTime_eq {A : Set Sph} {t : ℝ} (ht : t ∈ 𝕀) (h : Y.run t ∈ A) (h1 : ∀ s ∈ Ico 0 t, Y.run s ∉ A) : Y.firstTime A = t := by
  have hb : BddBelow (insert 1 {t ∈ 𝕀 | Y.run t ∈ A}) := ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩
  refine le_antisymm (csInf_le hb (Or.inr ⟨ht, h⟩)) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
  rintro x (rfl | hx)
  · exact ht.2
  · exact not_lt.1 fun h2 => h1 x ⟨hx.1.1, h2⟩ hx.2

variable {D : HitBook}

theorem isClosed_test (D : HitBook) (i : HitName) : IsClosed (pt '' D.tests i) := ((N47_3Fin.tests_compact D i).image OnePoint.continuous_coe).isClosed

/-- **Tests of a curve are tests of every simple curve with the same tail.** -/
theorem reached_of_tail (hX : X.Simple) (hY : Y.Simple) {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (h : X.part s 1 = Y.part t 1)
    {l : List (ℝ × HitName)} (hXl : ∀ i l', l = i :: l' → ∀ x ∈ Icc 0 s, X.run x ∉ pt '' D.tests i.2)
    (hYl : ∀ i l', l = i :: l' → ∀ y ∈ Icc 0 t, Y.run y ∉ pt '' D.tests i.2) (hr : reached D Y l) : reached D X l := by
  match l, hr with
  | [], _ => trivial
  | (θ,i) :: l', hr =>
    have hA := isClosed_test D i
    set A := pt '' D.tests i
    obtain ⟨h1, h2, h3⟩ := hr
    set y := Y.firstTime A with ey
    have hyI : y ∈ 𝕀 := by
      refine ⟨h1.le, ?_⟩
      exact csInf_le ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩ (Or.inl rfl)
    have hmin := (run_firstTime_mem hA hyI h2).2.2.2
    have hty : t < y := not_le.1 fun e => hYl _ _ rfl y ⟨h1.le, e⟩ h2
    obtain ⟨x, hx, k1, k2, k3⟩ := cut_common ht.2.le hs.2.le h (part_nt hY ht.1 ht.2 le_rfl) ⟨hty.le, hyI.2⟩
    have hsx : s < x := hx.1.lt_of_ne fun e => hXl _ _ rfl s ⟨hs.1, le_rfl⟩ (by rw [e]; rw [k3]; exact h2)
    have hx0 : X.firstTime A = x := by
      refine firstTime_eq ⟨hs.1.trans hx.1, hx.2⟩ (by rw [k3]; exact h2) fun v hv hvA => ?_
      rcases le_or_gt v s with h4 | h4
      · exact hXl _ _ rfl v ⟨hv.1, h4⟩ hvA
      obtain ⟨z, hz, m1, -, m3⟩ := cut_common hsx.le hty.le k1.symm (part_nt hX hs.1 hsx hx.2) ⟨h4.le, hv.2.le⟩
      have h5 : y ≤ z := hmin z ⟨ht.1.trans hz.1, hz.2.trans hyI.2⟩ (by rw [m3]; exact hvA)
      have h6 : z = y := le_antisymm hz.2 h5
      exact hv.2.ne (hX ⟨hv.1, hv.2.le.trans hx.2⟩ ⟨hs.1.trans hx.1, hx.2⟩ (by rw [k3, ← m3, h6]))
    refine ⟨by rw [hx0]; exact hs.1.trans_lt hsx, by rw [hx0, k3]; exact h2, ?_⟩
    show reached D (X.part (X.firstTime A) 1) l'
    rw [hx0, k2]
    exact h3

/-- **A fixed path agrees with every limit whose paths continue it.** -/
theorem join_uniform {A U V : Set Sph} (hA : IsClosed A) (hV : IsOpen V) (hVU : V ⊆ U) {Xi Zi Z X : Curve} (hXi : Xi.Simple)
    (h0 : Xi.start = pt 0) (hZis : Zi.Simple) (hZs : Z.Simple) (hXs : X.Simple) (hp : Zi.Prefix Z) (hj : N47_3Fin.Joined A V Xi Zi)
    (h : ∀ V' ∈ 𝓝 (pt 0), ∃ Zi' Z' : Curve, Zi'.Prefix Z' ∧ Zi'.Simple ∧ Z'.Simple ∧ N47_3Fin.Joined A V' Xi Zi' ∧ N47_3Fin.Joined A V' X Z' ∧
      Continues A U Z Z') :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ c ∈ Ioo (0 : ℝ) 1, (Z.part 0 s).trace ⊆ V \ A ∧ Disjoint (X.part 0 c).trace A ∧ X.part c 1 = Z.part s 1 := by
  obtain ⟨s₀, hs₀, t₀, ht₀, h1, h2⟩ := hj
  rw [trace_zero_part _ hs₀, trace_zero_part _ ht₀] at h1
  have cX := N17_2Window.continuous_run Xi
  have hG : IsOpen (V \ A) := hV.sdiff hA
  -- a little further along `Xi`
  obtain ⟨n, hn, hn1, hnV⟩ : ∃ n > s₀, n < 1 ∧ Xi.run '' Icc 0 n ⊆ V \ A := by
    have h3 : ∀ᶠ x in 𝓝 s₀, Xi.run x ∈ V \ A := cX.continuousAt.eventually_mem (hG.mem_nhds (h1 (Or.inl ⟨s₀, ⟨hs₀.1.le, le_rfl⟩, rfl⟩)))
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨min (s₀ + ε / 2) ((s₀ + 1) / 2), lt_min (by linarith) (by linarith [hs₀.2]), (min_le_right _ _).trans_lt (by linarith [hs₀.2]), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt x s₀ with h5 | h5
    · exact h1 (Or.inl ⟨x, ⟨hx.1, h5⟩, rfl⟩)
    · refine h4 ?_
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [hx.2.trans (min_le_left _ _)]
  set m := (s₀ + n) / 2 with em
  have hm : m ∈ Ioo s₀ n := ⟨by rw [em]; linarith, by rw [em]; linarith⟩
  have hm0 : 0 < m := hs₀.1.trans hm.1
  have hmn : Xi.run m ≠ pt 0 := fun e => hm0.ne' (hXi ⟨hm0.le, (hm.2.trans hn1).le⟩ ⟨le_rfl, zero_le_one⟩ (by rw [e]; exact h0.symm))
  -- the piece from `m` to `n` in a prefix which follows `Xi`
  have key : ∀ {W W' : Curve} {s₁ t₁ : ℝ}, W.Prefix W' → W.Simple → W'.Simple → s₁ ∈ Ioo (0 : ℝ) 1 → t₁ ∈ Ioo (0 : ℝ) 1 → s₁ < m →
      Xi.run '' Icc 0 s₁ ∪ W.run '' Icc 0 t₁ ⊆ V \ A → Xi.part s₁ 1 = W.part t₁ 1 →
      ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ W'.run '' Icc 0 b ⊆ V \ A ∧ W'.part a b = Xi.part m n := by
    intro W W' s₁ t₁ hW h3 h4 hs₁ ht₁ h9 h7 h8
    obtain ⟨x, hx, k1, k2, k3⟩ := tail_from hXi ⟨ht₁.1.le, ht₁.2⟩ ⟨hs₁.1.le, hs₁.2⟩ h8.symm ⟨h9.le, hm.2.trans hn1⟩
    obtain ⟨y, hy, l1, l2, l3⟩ := tail_from hXi ⟨ht₁.1.le.trans hx.1, hx.2⟩ ⟨hm0.le, hm.2.trans hn1⟩ k2 ⟨hm.2.le, hn1⟩
    have hx0 : 0 < x := ht₁.1.trans_le hx.1
    have hxy : x < y := hy.1.lt_of_ne fun e => hm.2.ne (hXi ⟨hm0.le, (hm.2.trans hn1).le⟩ ⟨(hm0.trans hm.2).le, hn1.le⟩ (by rw [← k1, e, l1]))
    have hWs : W.start ≠ W.finish := fun e => zero_ne_one (h3 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e)
    obtain ⟨a, b, p1, p2, p3, p4, p5⟩ := N47_3Fin.pre_strict h4 hW hWs hx0 hxy hy.2
    refine ⟨a, b, p1, p2, p3, ?_, by rw [p5, l3]⟩
    have h10 : W'.run '' Icc a b = Xi.run '' Icc m n := by
      rw [← trace_part _ p1.le p2.le p3.le, p5, l3, trace_part _ hm0.le hm.2.le hn1.le]
    rw [image_glue _ p1.le p2.le, p4, h10, image_glue _ ht₁.1.le hx.1, ← trace_part _ ht₁.1.le hx.1 hx.2.le, k3, trace_part _ hs₁.1.le h9.le (hm.2.trans hn1).le]
    refine union_subset (union_subset (subset_union_right.trans h7) ?_) ?_
    · exact (image_mono (Icc_subset_Icc hs₁.1.le hm.2.le)).trans hnV
    · exact (image_mono (Icc_subset_Icc_left hm0.le)).trans hnV
  have hVA : V \ A ⊆ U \ A := fun x hx => ⟨hVU hx.1, hx.2⟩
  obtain ⟨a, b, p1, p2, p3, p4, p5⟩ := key hp hZis hZs hs₀ ht₀ hm.1 h1 h2
  have h0V : V ∩ {Xi.run m}ᶜ ∈ 𝓝 (pt 0) := inter_mem (hV.mem_nhds (by rw [← h0]; exact (h1 (Or.inl ⟨0, ⟨le_rfl, hs₀.1.le⟩, rfl⟩)).1))
    (isOpen_compl_singleton.mem_nhds (Ne.symm hmn))
  obtain ⟨Zi', Z', q1, q2, q3, ⟨s₁, hs₁, t₁, ht₁, q4, q5⟩, ⟨c₀, hc₀, e₀, he₀, q6, q7⟩, q8⟩ := h _ h0V
  rw [trace_zero_part _ hs₁, trace_zero_part _ ht₁] at q4
  rw [trace_zero_part _ hc₀, trace_zero_part _ he₀] at q6
  have hs₁m : s₁ < m := not_le.1 fun e => (q4 (Or.inl ⟨m, ⟨hm0.le, e⟩, rfl⟩)).1.2 rfl
  obtain ⟨a', b', r1, r2, r3, r4, r5⟩ := key q1 q2 q3 hs₁ ht₁ hs₁m (q4.trans fun x hx => ⟨hx.1.1, hx.2⟩) q5
  have e1 : Z.part a 1 = Z'.part a' 1 := by
    refine q8 a ⟨p1, p2.trans p3⟩ b ⟨p2, p3⟩ a' ⟨r1, r2.trans r3⟩ b' ⟨r2, r3⟩ ?_ (p5.trans r5.symm) (part_nt hZs p1.le p2 p3.le)
    rw [trace_zero_part _ ⟨p1.trans p2, p3⟩, trace_zero_part _ ⟨r1.trans r2, r3⟩]
    exact (union_subset p4 r4).trans hVA
  have e2 : Z'.run a' = Xi.run m := by
    have h3 := congrArg Curve.start r5
    rwa [run_part_zero, run_part_zero] at h3
  have hea : e₀ < a' := not_le.1 fun e => (q6 (Or.inr ⟨a', ⟨r1.le, e⟩, rfl⟩)).1.2 e2
  obtain ⟨c, hc, u1, u2, u3⟩ := tail_from q3 ⟨hc₀.1.le, hc₀.2⟩ ⟨he₀.1.le, he₀.2⟩ q7 ⟨hea.le, r2.trans r3⟩
  refine ⟨a, ⟨p1, p2.trans p3⟩, c, ⟨hc₀.1.trans_le hc.1, hc.2⟩, ?_, ?_, u2.trans e1.symm⟩
  · rw [trace_zero_part _ ⟨p1, p2.trans p3⟩]
    exact (image_mono (Icc_subset_Icc_right p2.le)).trans p4
  · rw [trace_zero_part _ ⟨hc₀.1.trans_le hc.1, hc.2⟩, image_glue _ hc₀.1.le hc.1, ← trace_part _ hc₀.1.le hc.1 hc.2.le, u3,
      trace_part _ he₀.1.le hea.le (r2.trans r3).le]
    refine disjoint_left.2 ?_
    rintro x (hx | hx)
    · exact (q6 (Or.inl hx)).2
    · exact (r4 (image_mono (Icc_subset_Icc he₀.1.le r2.le) hx)).2

end IGBlueprint.Lib.N47_4Fin
