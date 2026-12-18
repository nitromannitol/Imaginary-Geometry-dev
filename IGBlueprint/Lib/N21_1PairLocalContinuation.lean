import IGBlueprint.Lib.N21_1PairRadialOneContact
import IGBlueprint.Lib.N21_1PairInitial
import IGBlueprint.Lib.N21_1PairAgreement

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A finite family of initially interior angular paths stays uniformly
away from the singular endpoints on a positive common interval. -/
theorem finite_interior_window {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Angle} (hX : ∀ i, Continuous (X i)) (hY : ∀ i, Continuous (Y i))
    {z : ι → ℝ} (hx : ∀ i, X i 0=z i) (hy : ∀ i, Y i 0=z i)
    (G : Finset ι) (hz : ∀ i ∉ G, z i ∈ Ioo 0 (2*π)) {T : ℝ≥0} (hT : 0 < T) :
    ∃ ε : ℝ, 0 < ε ∧ ε < π ∧ ∃ s : ℝ≥0, 0 < s ∧ s ≤ T ∧
      ∀ i ∉ G, ∀ t ≤ s, X i t ∈ Icc ε (2*π-ε) ∧ Y i t ∈ Icc ε (2*π-ε) := by
  classical
  let A := insert π ((Finset.univ.filter (· ∉ G)).image (fun i => min (z i) (2*π-z i)))
  have hA : A.Nonempty := ⟨π,Finset.mem_insert_self _ _⟩
  have hpos (x : ℝ) (hx' : x ∈ A) : 0 < x := by
    rcases Finset.mem_insert.1 hx' with rfl | hh
    · exact Real.pi_pos
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hh
      have hi' := hz i (Finset.mem_filter.1 hi).2
      exact lt_min hi'.1 (sub_pos.2 hi'.2)
  let ε := A.min' hA/2
  have hmin := hpos _ (A.min'_mem hA)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεmin : ε < A.min' hA := by dsimp [ε]; linarith
  have hεπ := hεmin.trans_le (A.min'_le π (Finset.mem_insert_self _ _))
  have hzi (i : ι) (hi : i ∉ G) : z i ∈ Ioo ε (2*π-ε) := by
    have hm : min (z i) (2*π-z i) ∈ A := Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩,rfl⟩)
    have hh := hεmin.trans_le (A.min'_le _ hm)
    exact ⟨hh.trans_le (min_le_left _ _),by linarith [hh.trans_le (min_le_right _ _)]⟩
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ≥0), ∀ i ∉ G,
      X i t ∈ Ioo ε (2*π-ε) ∧ Y i t ∈ Ioo ε (2*π-ε) := by
    apply Filter.eventually_all.2
    intro i
    by_cases hi : i ∈ G
    · exact Filter.Eventually.of_forall fun _ hh => (hh hi).elim
    · have hx' : X i 0 ∈ Ioo ε (2*π-ε) := by rw [hx i]; exact hzi i hi
      have hy' : Y i 0 ∈ Ioo ε (2*π-ε) := by rw [hy i]; exact hzi i hi
      have ha : ∀ᶠ t in 𝓝 (0:ℝ≥0), X i t ∈ Ioo ε (2*π-ε) := (hX i).continuousAt (Ioo_mem_nhds hx'.1 hx'.2)
      have hb : ∀ᶠ t in 𝓝 (0:ℝ≥0), Y i t ∈ Ioo ε (2*π-ε) := (hY i).continuousAt (Ioo_mem_nhds hy'.1 hy'.2)
      exact (ha.and hb).mono fun _ h _ => h
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.1 hnear
  let s := min T (δ/2).toNNReal
  have hs : 0 < s := lt_min hT (Real.toNNReal_pos.2 (by positivity))
  refine ⟨ε,hε,hεπ,s,hs,min_le_left _ _,fun i hi t ht => ?_⟩
  have hd : dist t 0 < δ := by
    rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (show 0 ≤ (t:ℝ) from t.2)]
    have hh := NNReal.coe_le_coe.2 (ht.trans (min_le_right _ _))
    rw [Real.coe_toNNReal _ (by positivity)] at hh
    linarith
  obtain ⟨h1,h2⟩ := hball hd i hi
  exact ⟨Ioo_subset_Icc_self h1,Ioo_subset_Icc_self h2⟩

/-- Two frozen solutions from an admissible common cut word without an
opposite-side contact have a positive forward interval of agreement.
The orientation is selected so any present contact group is at zero. -/
theorem radial_local_agreement_no_opposite_of_noise_eq {q μ : ℝ} {a : CircleWord} {R S : Radial} {B B' : Angle}
    (hs : R.solves q μ a B) (hs' : S.solves q μ a B') (hB₀ : B 0 = 0)
    (ha : a.ordered) (haK : ¬ a.killed)
    (hno : ¬ ((∃ i : a.Idx, a.gap i = 0) ∧ ∃ j : a.Idx, a.gap j = 2*π))
    {T : ℝ≥0} (hT₀ : 0 < T) (hT : (T:ℝ≥0∞) ≤ R.life) (hT' : (T:ℝ≥0∞) ≤ S.life)
    (hB : ∀ t ≤ T, B t=B' t) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ T ∧ ∀ t ≤ s, R.W t=S.W t ∧ ∀ i, R.V i t=S.V i t := by
  classical
  by_cases hempty : Nonempty a.Idx
  · let reflect := decide (∃ i : a.Idx, a.gap i = 2*π)
    let z (i : a.Idx) := orientGap reflect (a.gap i)
    have hz (i : a.Idx) : z i ∈ Icc 0 (2*π) := by
      have hh := ha.2 i
      cases he : reflect
      · simpa [z,orientGap,he] using hh
      · simp only [z,orientGap,he,if_true,mem_Icc]
        constructor <;> linarith [hh.1,hh.2]
    have htop (i : a.Idx) : z i ≠ 2*π := by
      by_contra hh
      cases he : reflect
      · have hi : a.gap i=2*π := by simpa [z,orientGap,he] using hh
        have hn : ¬ ∃ j : a.Idx, a.gap j=2*π := by simpa [reflect] using he
        exact hn ⟨i,hi⟩
      · have htop' : ∃ j : a.Idx, a.gap j=2*π := by simpa [reflect] using he
        have hi : a.gap i=0 := by simp [z,orientGap,he] at hh; linarith
        exact hno ⟨⟨i,hi⟩,htop'⟩
    let G := Finset.univ.filter fun i => z i = 0
    have hreg (i : a.Idx) (hi : i ∉ G) : z i ∈ Ioo 0 (2*π) := by
      have hi' : z i ≠ 0 := by simpa [G] using hi
      exact ⟨lt_of_le_of_ne (hz i).1 (Ne.symm hi'),lt_of_le_of_ne (hz i).2 (htop i)⟩
    have hρ : -2 < ∑ i ∈ G, a.ρ i := by
      have hh : -2 < a.atGap 0 ∧ -2 < a.atGap (2*π) := by simpa [CircleWord.killed,not_or,not_le] using haK
      cases he : reflect
      · have heG : ∑ i ∈ G, a.ρ i = a.atGap 0 := by
          simp [G,z,orientGap,he,CircleWord.atGap,Finset.sum_filter]
        rw [heG]; exact hh.1
      · have heG : ∑ i ∈ G, a.ρ i = a.atGap (2*π) := by
          simp only [G,z,orientGap,he,if_true,CircleWord.atGap,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          have hiff : 2*π-a.gap i=0 ↔ a.gap i=2*π := by constructor <;> intro h <;> linarith
          by_cases hi : a.gap i=2*π
          · rw [if_pos (hiff.2 hi),if_pos hi]
          · rw [if_neg (fun h => hi (hiff.1 h)),if_neg hi]
        rw [heG]; exact hh.2
    obtain ⟨k,hk⟩ : ∃ k : a.Idx, ∀ i ∈ G, a.gap i=a.gap k := by
      by_cases hG : G.Nonempty
      · obtain ⟨k,hk⟩ := hG
        refine ⟨k,fun i hi => orientGap_injective reflect ?_⟩
        have hki : z k=0 := (Finset.mem_filter.1 hk).2
        have hii : z i=0 := (Finset.mem_filter.1 hi).2
        exact hii.trans hki.symm
      · obtain ⟨k⟩ := hempty
        exact ⟨k,fun i hi => (hG ⟨i,hi⟩).elim⟩
    let X (i : a.Idx) (t : ℝ≥0) := orientGap reflect (R.gap a i t)
    let Y (i : a.Idx) (t : ℝ≥0) := orientGap reflect (S.gap a i t)
    have hX (i : a.Idx) : Continuous (X i) := (continuous_orientGap reflect).comp (((hs.1.2.1 _).add continuous_const).sub hs.1.1)
    have hY (i : a.Idx) : Continuous (Y i) := (continuous_orientGap reflect).comp (((hs'.1.2.1 _).add continuous_const).sub hs'.1.1)
    have hx (i : a.Idx) : X i 0=z i := congrArg (orientGap reflect) (radial_gap_zero hs hB₀ i)
    have hy (i : a.Idx) : Y i 0=z i := congrArg (orientGap reflect) (radial_gap_zero hs' (by rw [← hB 0 zero_le]; exact hB₀) i)
    obtain ⟨ε,hε,hεπ,s,hs₀,hsT,hh⟩ := finite_interior_window hX hY hx hy G hreg hT₀
    have he := radial_one_contact_window_unique_of_noise_eq hs hs' ((ENNReal.coe_le_coe.2 hsT).trans hT)
      ((ENNReal.coe_le_coe.2 hsT).trans hT') (fun t ht => hB t (ht.trans hsT)) reflect k G hk hρ hε hεπ
      (fun i hi t ht => (hh i hi t ht).1) (fun i hi t ht => (hh i hi t ht).2)
    exact ⟨s,hs₀,hsT,he⟩
  · have hlen : a.data.length=0 := by
      by_contra h
      exact hempty ⟨⟨0,Nat.pos_of_ne_zero h⟩⟩
    letI : IsEmpty a.Idx := ⟨fun i => hempty ⟨i⟩⟩
    refine ⟨T,hT₀,le_rfl,fun t ht => ?_⟩
    have h1 := (hs.2 t ((ENNReal.coe_le_coe.2 ht).trans hT)).2.2.2
    have h2 := (hs'.2 t ((ENNReal.coe_le_coe.2 ht).trans hT')).2.2.2
    simp only [Finset.univ_eq_empty,Finset.sum_empty] at h1 h2
    rw [← hB t ht] at h2
    exact ⟨h1.trans h2.symm,fun i => by rw [hs.1.2.2.1 i (by simp [hlen]),hs'.1.2.2.1 i (by simp [hlen])]⟩

theorem radial_local_agreement_no_opposite {q μ : ℝ} {a : CircleWord} {R S : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hs' : S.solves q μ a B) (hB₀ : B 0 = 0)
    (ha : a.ordered) (haK : ¬ a.killed)
    (hno : ¬ ((∃ i : a.Idx, a.gap i = 0) ∧ ∃ j : a.Idx, a.gap j = 2*π))
    {T : ℝ≥0} (hT₀ : 0 < T) (hT : (T:ℝ≥0∞) ≤ R.life) (hT' : (T:ℝ≥0∞) ≤ S.life) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ T ∧ ∀ t ≤ s, R.W t=S.W t ∧ ∀ i, R.V i t=S.V i t :=
  radial_local_agreement_no_opposite_of_noise_eq hs hs' hB₀ ha haK hno hT₀ hT hT' (fun _ _ => rfl)

end IGBlueprint.Lib.N21_1Pair
