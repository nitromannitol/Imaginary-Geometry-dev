import IGBlueprint.Meetings

/-! Orient the joined slit so that the arrival lies on the chosen chart ray. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N27_2

theorem arms {e : Side} {a b : Passage} {s t : ℝ} (hp : a.pairedAt b s t)
    {F : Flattening} (hf : F.straight a s)
    (hb : ∀ᶠ u in 𝓝[<] t, 0 < F.height e b u) :
    ∃ (p : ℝ → ℂ) (d : ℝ), 0 < d ∧ ContinuousOn p (Icc (-d) d) ∧ InjOn p (Icc (-d) d) ∧
      p 0 = a.pos s ∧ (∀ u, s < u → p (-e.sign*(u-s)) = a.pos u) ∧
      ∀ v, v < t → p (-e.sign*(v-t)) = b.pos v := by
  obtain ⟨⟨d₁,h₁,-,ca,ia,-⟩,⟨d₂,h₂,-,cb,ib,-⟩,he⟩ := hp
  obtain ⟨-,-,N,hN,-,hn⟩ := hf
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨l,hl,hlb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hb
  have hlt : l < t := hl
  let d := min (min d₁ d₂) (min (δ/2) ((t-l)/2))
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ d₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : d ≤ d₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hd3 : d ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd4 : d ≤ (t-l)/2 := (min_le_right _ _).trans (min_le_right _ _)
  let J := Icc (-d) d
  have ma {r : ℝ} (hr : r ∈ J) : s+r ∈ Icc (s-d₁) (s+d₁) :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have mb {r : ℝ} (hr : r ∈ J) : t+r ∈ Icc (t-d₂) (t+d₂) :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have sep {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) (hv0 : ¬ 0 ≤ v) :
      a.pos (s+u) ≠ b.pos (t+v) := by
    have hU : s+u ∈ N := hδN (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
      constructor <;> linarith [hu.1,hu.2])
    have hB : 0 < F.height e b (t+v) := hlb ⟨by linarith [hv.1],by linarith⟩
    intro h
    simp [Flattening.height,← h,hn _ hU] at hB
  let q : ℝ → ℂ := fun r => if 0 ≤ r then a.pos (s+r) else b.pos (t+r)
  have cq : ContinuousOn q J := by
    refine ContinuousOn.if ?_ ?_ ?_
    · intro r hr
      have h : 0 = r := frontier_le_subset_eq continuous_const continuous_id hr.2
      simpa [← h] using he
    · exact ca.comp (continuous_const.add continuous_id).continuousOn fun _ hr => ma hr.1
    · exact cb.comp (continuous_const.add continuous_id).continuousOn fun _ hr => mb hr.1
  have iq : InjOn q J := by
    intro u hu v hv h
    unfold q at h
    split_ifs at h with h1 h2 h2
    · exact add_left_cancel (ia (ma hu) (ma hv) h)
    · exact (sep hu hv h2 h).elim
    · exact (sep hv hu h1 h.symm).elim
    · exact add_left_cancel (ib (mb hu) (mb hv) h)
  let o : ℝ → ℝ := fun r => -e.sign*r
  have ho : Function.Involutive o := by
    intro r; cases e <;> simp [o,Side.sign]
  have hm : MapsTo o J J := by
    intro r hr
    cases e <;> simp [o,Side.sign,J] <;> constructor <;> linarith [hr.1,hr.2]
  refine ⟨q ∘ o,d,hd,cq.comp (by unfold o; fun_prop) hm,iq.comp ho.injective.injOn hm,?_,?_,?_⟩
  · simp [o,q]
  · intro u hu
    change q (o (o (u-s))) = _
    rw [ho]; simp [q,sub_nonneg.mpr hu.le]
  · intro v hv
    change q (o (o (v-t))) = _
    rw [ho]; simp [q,not_le.mpr (sub_neg.mpr hv)]

end IGBlueprint.Lib.N27_2
