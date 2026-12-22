import IGBlueprint.Lib.N28_1FinTopo

/-! Countable tests for repeats and for hits of the ends of `[0,2π]` on
compact time intervals, and the first repeat. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1Fin

/-- A planar path with a gap process. -/
abbrev Traj := ℝ → ℂ × ℝ

def clamp (m t x : ℝ) : ℝ := max m (min t x)

theorem continuous_clamp (m t : ℝ) : Continuous (clamp m t) := continuous_const.max (continuous_const.min continuous_id)

theorem clamp_mem {m t : ℝ} (h : m ≤ t) (x : ℝ) : clamp m t x ∈ Icc m t := ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem clamp_of_mem {m t x : ℝ} (hx : x ∈ Icc m t) : clamp m t x = x := by
  unfold clamp
  rw [min_eq_right hx.2,max_eq_right hx.1]

/-- There is a repeat on `[m,t]`. -/
def Rpt (γ : ℝ → ℂ) (m t : ℝ) : Prop := ∃ u v, m ≤ u ∧ u < v ∧ v ≤ t ∧ γ u = γ v

/-- There is a hit of an end of `[0,2π]` on `[m,t]`. -/
def Col (g : ℝ → ℝ) (m t : ℝ) : Prop := ∃ v ∈ Icc m t, g v = 0 ∨ g v = 2*π

/-- The loop from `q` closes by time `t` before the gap reaches an end. -/
def Suc (γ : ℝ → ℂ) (g : ℝ → ℝ) (q t : ℝ) : Prop :=
  ∃ h ∈ Ioc q t, (∃ u ∈ Ico q h, γ u = γ h) ∧ ∀ v ∈ Ico q h, ¬ (g v = 0 ∨ g v = 2*π)

def rptTest (m t : ℝ) : Set Traj :=
  {y | ∃ k : ℕ, ∀ n : ℕ, ∃ u v : ℚ, 1/((k : ℝ)+1) ≤ clamp m t v-clamp m t u ∧
    ‖(y (clamp m t u)).1-(y (clamp m t v)).1‖ < 1/((n : ℝ)+1)}

def colTest (m t : ℝ) : Set Traj :=
  {y | ∀ n : ℕ, ∃ v : ℚ, |(y (clamp m t v)).2*(2*π-(y (clamp m t v)).2)| < 1/((n : ℝ)+1)}

def sucTest (q t : ℝ) : Set Traj :=
  rptTest q t ∩ ⋂ r : {r : ℚ // q < r ∧ (r : ℝ) < t}, ((colTest q r)ᶜ ∪ rptTest q r)

theorem measurableSet_rptTest (m t : ℝ) : MeasurableSet (rptTest m t) := by
  have he : rptTest m t = ⋃ k : ℕ, ⋂ n : ℕ, ⋃ u : ℚ, ⋃ v : ℚ,
      ({y : Traj | 1/((k : ℝ)+1) ≤ clamp m t v-clamp m t u} ∩
        {y : Traj | ‖(y (clamp m t u)).1-(y (clamp m t v)).1‖ < 1/((n : ℝ)+1)}) := by
    ext y
    simp only [rptTest,mem_ofPred_eq,mem_iUnion,mem_iInter,mem_inter_iff]
  rw [he]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u =>
    MeasurableSet.iUnion fun v => (MeasurableSet.const _).inter (measurableSet_lt (Measurable.norm ?_) measurable_const)
  exact (measurable_fst.comp (measurable_pi_apply _)).sub (measurable_fst.comp (measurable_pi_apply _))

theorem measurableSet_colTest (m t : ℝ) : MeasurableSet (colTest m t) := by
  have he : colTest m t = ⋂ n : ℕ, ⋃ v : ℚ,
      {y : Traj | |(y (clamp m t v)).2*(2*π-(y (clamp m t v)).2)| < 1/((n : ℝ)+1)} := by
    ext y
    simp only [colTest,mem_ofPred_eq,mem_iUnion,mem_iInter]
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun v => measurableSet_lt ?_ measurable_const
  have h : Measurable fun y : Traj => (y (clamp m t v)).2 := measurable_snd.comp (measurable_pi_apply _)
  exact (h.mul (measurable_const.sub h)).abs

theorem measurableSet_sucTest (q t : ℝ) : MeasurableSet (sucTest q t) :=
  (measurableSet_rptTest q t).inter (MeasurableSet.iInter fun _ =>
    (measurableSet_colTest _ _).compl.union (measurableSet_rptTest _ _))

theorem mem_rptTest {y : Traj} {m t : ℝ} (hmt : m ≤ t) (hy : ContinuousOn (fun s => (y s).1) (Icc m t)) :
    y ∈ rptTest m t ↔ Rpt (fun s => (y s).1) m t := by
  constructor
  · rintro ⟨k,hk⟩
    let K : Set (ℝ × ℝ) := (Icc m t ×ˢ Icc m t) ∩ {z | 1/((k : ℝ)+1) ≤ z.2-z.1}
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_snd.sub continuous_fst))
    have hf : ContinuousOn (fun z : ℝ × ℝ => ‖(y z.1).1-(y z.2).1‖) K :=
      ((hy.comp continuousOn_fst fun z hz => hz.1.1).sub (hy.comp continuousOn_snd fun z hz => hz.1.2)).norm
    have hin (u v : ℚ) (h : 1/((k : ℝ)+1) ≤ clamp m t v-clamp m t u) : (clamp m t u,clamp m t v) ∈ K :=
      ⟨⟨clamp_mem hmt _,clamp_mem hmt _⟩,h⟩
    obtain ⟨u₀,v₀,h0,-⟩ := hk 0
    obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨_,hin u₀ v₀ h0⟩ hf
    have hz0 : ‖(y z.1).1-(y z.2).1‖ = 0 := by
      by_contra hne
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
      obtain ⟨u,v,h1,h2⟩ := hk n
      exact absurd (hmin (hin u v h1)) (not_le.2 (h2.trans hn))
    have hk0 : (0 : ℝ) < 1/((k : ℝ)+1) := by positivity
    have hz2 : 1/((k : ℝ)+1) ≤ z.2-z.1 := hz.2
    exact ⟨z.1,z.2,hz.1.1.1,by linarith,hz.1.2.2,sub_eq_zero.1 (norm_eq_zero.1 hz0)⟩
  · rintro ⟨u,v,hu,huv,hv,he⟩
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.2 huv)
    refine ⟨k,fun n => ?_⟩
    have hyc : Continuous fun x => (y (clamp m t x)).1 := continuousOn_univ.1
      (hy.comp (continuous_clamp m t).continuousOn fun x _ => clamp_mem hmt x)
    have hO : IsOpen {z : ℝ × ℝ | 1/((k : ℝ)+1) < clamp m t z.2-clamp m t z.1 ∧
        ‖(y (clamp m t z.1)).1-(y (clamp m t z.2)).1‖ < 1/((n : ℝ)+1)} :=
      (isOpen_lt continuous_const (((continuous_clamp m t).comp continuous_snd).sub
        ((continuous_clamp m t).comp continuous_fst))).inter
        (isOpen_lt ((hyc.comp continuous_fst).sub (hyc.comp continuous_snd)).norm continuous_const)
    have hne : (u,v) ∈ {z : ℝ × ℝ | 1/((k : ℝ)+1) < clamp m t z.2-clamp m t z.1 ∧
        ‖(y (clamp m t z.1)).1-(y (clamp m t z.2)).1‖ < 1/((n : ℝ)+1)} := by
      change 1/((k : ℝ)+1) < clamp m t v-clamp m t u ∧ ‖(y (clamp m t u)).1-(y (clamp m t v)).1‖ < 1/((n : ℝ)+1)
      rw [clamp_of_mem ⟨hu,huv.le.trans hv⟩,clamp_of_mem ⟨hu.trans huv.le,hv⟩]
      refine ⟨hk,?_⟩
      have he' : (y u).1 = (y v).1 := he
      rw [he',sub_self,norm_zero]
      positivity
    obtain ⟨⟨a,b⟩,hab⟩ := (Rat.denseRange_cast.prodMap Rat.denseRange_cast).exists_mem_open hO ⟨_,hne⟩
    exact ⟨a,b,hab.1.le,hab.2⟩

theorem mem_colTest {y : Traj} {m t : ℝ} (hmt : m ≤ t) (hy : ContinuousOn (fun s => (y s).2) (Icc m t)) :
    y ∈ colTest m t ↔ Col (fun s => (y s).2) m t := by
  have hf : ContinuousOn (fun s => |(y s).2*(2*π-(y s).2)|) (Icc m t) := (hy.mul (continuousOn_const.sub hy)).abs
  constructor
  · intro h
    obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hmt) hf
    have h0 : |(y z).2*(2*π-(y z).2)| = 0 := by
      by_contra hne
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne))
      obtain ⟨v,hv⟩ := h n
      exact absurd (hmin (clamp_mem hmt v)) (not_le.2 (hv.trans hn))
    refine ⟨z,hz,?_⟩
    rcases mul_eq_zero.1 (abs_eq_zero.1 h0) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro ⟨v,hv,hg⟩ n
    have hyc : Continuous fun x => |(y (clamp m t x)).2*(2*π-(y (clamp m t x)).2)| := continuousOn_univ.1
      (hf.comp (continuous_clamp m t).continuousOn fun x _ => clamp_mem hmt x)
    have hO : IsOpen {x : ℝ | |(y (clamp m t x)).2*(2*π-(y (clamp m t x)).2)| < 1/((n : ℝ)+1)} :=
      isOpen_lt hyc continuous_const
    refine Rat.denseRange_cast.exists_mem_open hO ⟨v,?_⟩
    change |(y (clamp m t v)).2*(2*π-(y (clamp m t v)).2)| < 1/((n : ℝ)+1)
    rw [clamp_of_mem hv]
    have h0 : (y v).2*(2*π-(y v).2) = 0 := by
      have hg' : (y v).2 = 0 ∨ (y v).2 = 2*π := hg
      rcases hg' with h1 | h1 <;> rw [h1] <;> ring
    rw [h0,abs_zero]
    positivity

/-! ### Repeats of the exponential of a simple path -/

variable {γ l : ℝ → ℂ} {m t : ℝ}

/-- Repeats are separated in time. -/
theorem repeat_sep (hl : ContinuousOn l (Icc m t)) (hi : InjOn l (Icc m t)) (he : ∀ s ∈ Icc m t, Complex.exp (l s) = γ s) :
    ∃ δ > 0, ∀ u v, m ≤ u → u < v → v ≤ t → γ u = γ v → δ ≤ v-u := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hl) (2*π)
    Real.two_pi_pos
  refine ⟨δ,hδ,fun u v hu huv hv hγ => ?_⟩
  by_contra! hlt
  have hum : u ∈ Icc m t := ⟨hu,huv.le.trans hv⟩
  have hvm : v ∈ Icc m t := ⟨hu.trans huv.le,hv⟩
  have h1 := h u hum v hvm (by rw [Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.2 huv)]; exact hlt)
  rw [←he u hum,←he v hvm] at hγ
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hγ
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero,zero_mul,add_zero] at hn
    exact huv.ne (hi hum hvm hn)
  rw [dist_eq_norm,hn,add_sub_cancel_left,norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_intCast,mul_one] at h1
  have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  nlinarith [Real.pi_pos]

/-- The first repeat is attained. -/
theorem exists_first (hl : ContinuousOn l (Icc m t)) (hi : InjOn l (Icc m t)) (he : ∀ s ∈ Icc m t, Complex.exp (l s) = γ s)
    (h : Rpt γ m t) : ∃ T ∈ Ioc m t, (∃ u ∈ Ico m T, γ u = γ T) ∧ InjOn γ (Ico m T) := by
  obtain ⟨δ,hδ,hsep⟩ := repeat_sep hl hi he
  have hγ : ContinuousOn γ (Icc m t) := (Complex.continuous_exp.comp_continuousOn hl).congr fun s hs => (he s hs).symm
  let K : Set (ℝ × ℝ) := {z | z ∈ {z : ℝ × ℝ | z ∈ Icc m t ×ˢ Icc m t ∧ δ ≤ z.2-z.1} ∧ γ z.1 = γ z.2}
  have hK₀ : IsCompact {z : ℝ × ℝ | z ∈ Icc m t ×ˢ Icc m t ∧ δ ≤ z.2-z.1} := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst))
  have hK : IsCompact K := by
    have hf : ContinuousOn (fun z : ℝ × ℝ => γ z.1-γ z.2) {z : ℝ × ℝ | z ∈ Icc m t ×ˢ Icc m t ∧ δ ≤ z.2-z.1} :=
      (hγ.comp continuousOn_fst fun z hz => hz.1.1).sub (hγ.comp continuousOn_snd fun z hz => hz.1.2)
    have h1 := hf.preimage_isClosed_of_isClosed hK₀.isClosed (isClosed_singleton (x := (0 : ℂ)))
    refine (hK₀.inter_right (h1)).of_isClosed_subset ?_ ?_
    · refine (?_ : K = _) ▸ h1
      ext z
      exact and_congr_right fun _ => sub_eq_zero.symm
    · exact fun z hz => ⟨hz.1,hz.1,sub_eq_zero.2 hz.2⟩
  obtain ⟨u₀,v₀,h1,h2,h3,h4⟩ := h
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨(u₀,v₀),⟨⟨⟨h1,h2.le.trans h3⟩,⟨h1.trans h2.le,h3⟩⟩,hsep u₀ v₀ h1 h2 h3 h4⟩,h4⟩
    continuousOn_snd
  have hz2 : δ ≤ z.2-z.1 := hz.1.2
  have hzT : z.2 ∈ Ioc m t := ⟨by linarith [hz.1.1.1.1],hz.1.1.2.2⟩
  refine ⟨z.2,hzT,⟨z.1,⟨hz.1.1.1.1,by linarith⟩,hz.2⟩,?_⟩
  have key : ∀ a ∈ Ico m z.2, ∀ b ∈ Ico m z.2, a < b → γ a ≠ γ b := by
    intro a ha b hb hab hγab
    have hbt : b ≤ t := hb.2.le.trans hzT.2
    have h5 : (a,b) ∈ K := ⟨⟨⟨⟨ha.1,hab.le.trans hbt⟩,⟨hb.1,hbt⟩⟩,hsep a b ha.1 hab hbt hγab⟩,hγab⟩
    exact absurd (hmin h5) (not_le.2 hb.2)
  intro a ha b hb hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (key a ha b hb h)
  · exact h
  · exact absurd hab.symm (key b hb a ha h)

/-- The countable test for an early closing. -/
theorem mem_sucTest {y : Traj} {q t : ℝ} (hqt : q ≤ t) (hy1 : ContinuousOn (fun s => (y s).1) (Icc q t))
    (hy2 : ContinuousOn (fun s => (y s).2) (Icc q t)) {l : ℝ → ℂ} (hl : ContinuousOn l (Icc q t))
    (hi : InjOn l (Icc q t)) (he : ∀ s ∈ Icc q t, Complex.exp (l s) = (y s).1) :
    y ∈ sucTest q t ↔ Suc (fun s => (y s).1) (fun s => (y s).2) q t := by
  have hsub {r : ℝ} (hr : r ≤ t) : Icc q r ⊆ Icc q t := Icc_subset_Icc_right hr
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨T,hT,hu,hinj⟩ := exists_first hl hi he ((mem_rptTest hqt hy1).1 h1)
    refine ⟨T,hT,hu,fun v hv hc => ?_⟩
    obtain ⟨r,hr1,hr2⟩ := exists_rat_btwn hv.2
    have hqr : q < r := hv.1.trans_lt hr1
    have hrt : (r : ℝ) < t := hr2.trans_le hT.2
    have h3 := mem_iInter.1 h2 ⟨r,hqr,hrt⟩
    rcases h3 with h3 | h3
    · exact h3 ((mem_colTest hqr.le (hy2.mono (hsub hrt.le))).2 ⟨v,⟨hv.1,hr1.le⟩,hc⟩)
    · obtain ⟨a,b,ha,hab,hb,hγ⟩ := (mem_rptTest hqr.le (hy1.mono (hsub hrt.le))).1 h3
      exact hab.ne (hinj ⟨ha,hab.trans (hb.trans_lt hr2)⟩ ⟨ha.trans hab.le,hb.trans_lt hr2⟩ hγ)
  · rintro ⟨h,hh,⟨u,hu,hγ⟩,hc⟩
    refine ⟨(mem_rptTest hqt hy1).2 ⟨u,h,hu.1,hu.2,hh.2,hγ⟩,mem_iInter.2 fun ⟨r,hr1,hr2⟩ => ?_⟩
    rcases lt_or_ge (r : ℝ) h with h1 | h1
    · refine Or.inl fun h2 => ?_
      obtain ⟨v,hv,hv2⟩ := (mem_colTest hr1.le (hy2.mono (hsub hr2.le))).1 h2
      exact hc v ⟨hv.1,hv.2.trans_lt h1⟩ hv2
    · exact Or.inr ((mem_rptTest hr1.le (hy1.mono (hsub hr2.le))).2 ⟨u,h,hu.1,hu.2,h1,hγ⟩)

end IGBlueprint.Lib.N28_1Fin
