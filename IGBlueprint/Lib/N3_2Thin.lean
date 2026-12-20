import IGBlueprint.Lib.N3_2Disks

/-! A simple chord avoiding the negative rational points has no interval of
shore contacts. Consequently the component times are dense. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N3_2

def Thin (c : Curve) : Prop := ∀ x : ℚ, (x : ℝ) < 0 → realPt x ∉ c.trace

theorem thin_ae {k d : ℝ} (hk : flowing k) (hd : -2 < d) :
    ∀ᵐ c ∂adjLaw k d 0, Free c ∧ Thin c := by
  have h (x : ℚ) : ∀ᵐ c ∂adjLaw k d 0, (x : ℝ) < 0 → realPt x ∉ c.trace := by
    by_cases hx : (x : ℝ) < 0
    · exact (miss_negative hk hd hx).mono fun c h _ => h
    · exact Eventually.of_forall fun c h => (hx h).elim
  filter_upwards [free_adj ⟨hk.1,hk.2.le⟩ hd le_rfl,ae_all_iff.2 h] with c hc h'
  exact ⟨hc,h'⟩

variable {c : Curve} {a b : ℝ}

theorem not_all_contacts (hc : Free c) (hm : Thin c) (hab : a < b) (hb : b < 1) :
    ¬ Icc a b ⊆ contacts c := by
  intro h
  have hfin {t : ℝ} (ht : t ∈ Icc a b) : ∃ x : ℝ, x ≤ 0 ∧ c.run t = realPt x := by
    rcases negative_cases (h ht).2 with e|e
    · have h1 : c.run 1 = pole := hc.2.1.2.1
      exact ((ht.2.trans_lt hb).ne (hc.1 (h ht).1 (end_contacts hc.2.1).2.1 (e.trans h1.symm))).elim
    exact e
  obtain ⟨x,hx,ex⟩ := hfin (left_mem_Icc.2 hab.le)
  obtain ⟨y,hy,ey⟩ := hfin (right_mem_Icc.2 hab.le)
  have ho := contact_order hc (h (left_mem_Icc.2 hab.le)) (h (right_mem_Icc.2 hab.le)) hab
  simp only [Function.comp_apply,ex,ey] at ho
  have hyx : y < x := by
    rcases lt_trichotomy y x with h'|h'|h'
    · exact h'
    · exact (ho.ne (by rw [h'])).elim
    · exact (ho.not_ge (height_order hy h').le).elim
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hyx
  have hq0 := hq'.trans_le hx
  have hqc : realPt q ∈ negativeShore :=
    subset_closure (N9_8.mem_physicalRay.mpr (by simp [Side.sign,hq0]))
  have hcont : ContinuousOn (heightOf ∘ c.run) (Icc a b) :=
    height_cont.comp (N17_2Window.continuous_run c).continuousOn (fun _ ht => negative_subset (h ht).2)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab.le hcont
    (show heightOf (realPt q) ∈ Icc _ _ from by
      simp only [Function.comp_apply,ex,ey]
      exact ⟨(height_order hx hq').le,(height_order hq0.le hq).le⟩)
  exact hm q hq0 ⟨t,(h ht).1,height_inj (h ht).2 hqc he⟩

theorem exists_noncontact (hc : Free c) (hm : Thin c) (hab : a < b) (hb : b ≤ 1) :
    ∃ t ∈ Ioo a b, t ∉ contacts c := by
  obtain ⟨s,has,hsb⟩ := exists_between hab
  obtain ⟨u,hsu,hub⟩ := exists_between hsb
  by_contra! h
  exact not_all_contacts hc hm hsu (hub.trans_le hb) fun t ht =>
    h t ⟨has.trans_le ht.1,ht.2.trans_lt hub⟩

theorem gaps_dense (hc : Free c) (hm : Thin c) :
    unitInterval ⊆ closure (unitInterval \ contacts c) := by
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a := max 0 (t-ε)
  let b := min 1 (t+ε)
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith))
  obtain ⟨s,hs,hn⟩ := exists_noncontact hc hm hab (min_le_left _ _)
  obtain ⟨h0,hlo⟩ := max_lt_iff.mp hs.1
  obtain ⟨h1,hhi⟩ := lt_min_iff.mp hs.2
  exact ⟨s,⟨⟨h0.le,h1.le⟩,hn⟩,by rw [Real.dist_eq,abs_lt];constructor <;> linarith⟩

end IGBlueprint.Lib.N3_2
