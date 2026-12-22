import IGBlueprint.Lib.N34_4Walk
import IGBlueprint.Lib.N34_4Tail
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N27_1ShortTail
import IGBlueprint.Lib.N28_2PlaneReg
import IGBlueprint.Lib.CurveMeasCore

/-! 34.4 `walk_cells`, step 3: the constant between the lifts of two merging arms. The arms are
equal after the merger only up to Fréchet distance zero; if no arm is constant on an interval this
is an exact reparametrization, and the tails on one line fix the constant. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5 IGBlueprint.Lib.CurveMeas

/-- A curve is nowhere constant. -/
def NoStall (c : Curve) :=
  ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ¬ ∀ t ∈ Icc x y, c.run t = c.run x

lemma partOf_run (c : Curve) (m : ℝ) (u : unitInterval) :
    partOf c.rep m 1 u = c.run (m + (1 - m) * u) := by
  rw [N17_2Window.run_eq]
  rfl

lemma noStall_partOf {c : Curve} (hc : NoStall c) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    ∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, partOf c.rep m 1 t = partOf c.rep m 1 a := by
  intro a b hab h
  have h1 : (0 : ℝ) < 1 - m := by linarith [hm.2]
  have hab' : (a : ℝ) < b := hab
  refine hc (m + (1 - m) * a) (m + (1 - m) * b) ?_ ?_ ?_ fun r hr => ?_
  · nlinarith [a.2.1, hm.1]
  · nlinarith
  · nlinarith [b.2.2]
  · have hu1 : (a : ℝ) ≤ (r - m) / (1 - m) := by
      rw [le_div_iff₀ h1]; linarith [hr.1]
    have hu2 : (r - m) / (1 - m) ≤ (b : ℝ) := by
      rw [div_le_iff₀ h1]; linarith [hr.2]
    have hmem : (r - m) / (1 - m) ∈ unitInterval := ⟨a.2.1.trans hu1, hu2.trans b.2.2⟩
    have := h ⟨_, hmem⟩ ⟨hu1, hu2⟩
    rw [partOf_run, partOf_run] at this
    have e : m + (1 - m) * ((r - m) / (1 - m)) = r := by field_simp; ring
    rwa [e] at this

/-- The arms after the merger are exact reparametrizations of one another. -/
lemma tail_reparam {c d : Curve} (hc : NoStall c) (hd : NoStall d) {m1 m2 : ℝ}
    (h1 : m1 ∈ Ioo (0 : ℝ) 1) (h2 : m2 ∈ Ioo (0 : ℝ) 1) (h : c.part m1 1 = d.part m2 1) :
    ∃ e : ℝ → ℝ, ContinuousOn e (Ico m1 1) ∧ StrictMonoOn e (Ico m1 1) ∧ e m1 = m2 ∧
      MapsTo e (Ico m1 1) (Ico m2 1) ∧ SurjOn e (Ico m1 1) (Ico m2 1) ∧
      ∀ v ∈ Ico m1 1, c.run v = d.run (e v) := by
  have h0 : matchCost (partOf c.rep m1 1) (partOf d.rep m2 1) = 0 :=
    matchCost_eq_zero_of_ofRaw_eq (by rw [← part_eq_partOf, ← part_eq_partOf, h])
  obtain ⟨φ, hφ⟩ := N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost h0 (noStall_partOf hc h1)
    (noStall_partOf hd h2)
  have k1 : (0 : ℝ) < 1 - m1 := by linarith [h1.2]
  have k2 : (0 : ℝ) < 1 - m2 := by linarith [h2.2]
  have hφ0 : φ 0 = 0 := φ.map_bot
  have hφ1 : φ 1 = 1 := φ.map_top
  set u : ℝ → unitInterval := fun v => projIcc 0 1 zero_le_one ((v - m1) / (1 - m1)) with hu
  set e : ℝ → ℝ := fun v => m2 + (1 - m2) * (φ (u v) : ℝ) with he
  have huv : ∀ v ∈ Ico m1 1, (u v : ℝ) = (v - m1) / (1 - m1) := by
    intro v hv
    have hm : (v - m1) / (1 - m1) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hv.1]) k1.le, ?_⟩
      rw [div_le_one k1]; linarith [hv.2]
    simp only [hu, projIcc_of_mem zero_le_one hm]
  have hmono : StrictMonoOn e (Ico m1 1) := by
    intro x hx y hy hxy
    have h3 : u x < u y := by
      change (u x : ℝ) < u y
      rw [huv x hx, huv y hy]
      exact div_lt_div_of_pos_right (by linarith) k1
    have h4 : (φ (u x) : ℝ) < φ (u y) := φ.strictMono h3
    simp only [he]
    nlinarith
  have hem : e m1 = m2 := by
    have : u m1 = 0 := by
      apply Subtype.ext
      rw [huv m1 ⟨le_rfl, h1.2⟩]
      simp
    simp [he, this, hφ0]
  have hmaps : MapsTo e (Ico m1 1) (Ico m2 1) := by
    intro v hv
    have h3 : u v < 1 := by
      change (u v : ℝ) < 1
      rw [huv v hv, div_lt_one k1]; linarith [hv.2]
    have h4 : (φ (u v) : ℝ) < 1 := by
      have := φ.strictMono h3
      rw [hφ1] at this
      exact this
    refine ⟨?_, ?_⟩
    · simp only [he]; nlinarith [(φ (u v)).2.1]
    · simp only [he]; nlinarith
  refine ⟨e, ?_, hmono, hem, hmaps, fun y hy => ?_, fun v hv => ?_⟩
  · have : Continuous e := by
      simp only [he, hu]
      exact continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
        (φ.toHomeomorph.continuous.comp (continuous_projIcc.comp
          ((continuous_id.sub continuous_const).div_const _)))))
    exact this.continuousOn
  · have hm : (y - m2) / (1 - m2) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hy.1]) k2.le, ?_⟩
      rw [div_le_one k2]; linarith [hy.2]
    set z : unitInterval := φ.symm ⟨_, hm⟩ with hz
    have hz1 : (z : ℝ) < 1 := by
      have h3 : (⟨_, hm⟩ : unitInterval) < 1 := by
        change (y - m2) / (1 - m2) < 1
        rw [div_lt_one k2]; linarith [hy.2]
      have := φ.symm.strictMono h3
      exact (show z < 1 from this.trans_eq φ.symm.map_top)
    have hv : m1 + (1 - m1) * (z : ℝ) ∈ Ico m1 1 :=
      ⟨by nlinarith [z.2.1], by nlinarith⟩
    refine ⟨_, hv, ?_⟩
    have huz : u (m1 + (1 - m1) * (z : ℝ)) = z := by
      apply Subtype.ext
      rw [huv _ hv]
      field_simp
      ring
    show m2 + (1 - m2) * (φ (u (m1 + (1 - m1) * (z : ℝ))) : ℝ) = y
    rw [huz, hz, φ.apply_symm_apply]
    change m2 + (1 - m2) * ((y - m2) / (1 - m2)) = y
    field_simp
    ring
  · have h3 := hφ (u v)
    rw [partOf_run, partOf_run] at h3
    have e1 : m1 + (1 - m1) * (u v : ℝ) = v := by
      rw [huv v hv]; field_simp; ring
    rw [e1] at h3
    exact h3.symm

/-- A tail of a strictly monotone parametrization. -/
lemma bij_tail {τ : ℝ → ℝ} {s t v0 : ℝ} (hτ : StrictMonoOn τ (Ico s 1))
    (hb : BijOn τ (Ico s 1) (Ici t)) (h : v0 ∈ Ico s 1) : BijOn τ (Ico v0 1) (Ici (τ v0)) := by
  have hsub : Ico v0 1 ⊆ Ico s 1 := Ico_subset_Ico_left h.1
  refine ⟨fun v hv => hτ.monotoneOn h (hsub hv) hv.1, hτ.injOn.mono hsub, fun y hy => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hb.surjOn (show y ∈ Ici t from mem_Ici.2 (le_trans (mem_Ici.1 (hb.mapsTo h)) (mem_Ici.1 hy)))
  exact ⟨v, ⟨(hτ.le_iff_le h hv).1 hy, hv.2⟩, rfl⟩

/-- **Step 3.** The lifts of two merging arms whose tails lie on the turns `N`, `N'` of one line
differ at the merger by `2π(N - N')`. -/
theorem merger_const {c d : Curve} (hc : NoStall c) (hd : NoStall d) (w : ℂ) (a : Passage)
    (ha : a.line) {l l' : ℝ → ℂ} (hl : ContinuousOn l (Ico 0 1)) (hl' : ContinuousOn l' (Ico 0 1))
    (he : ∀ v ∈ Ico (0 : ℝ) 1, pt (Complex.exp (l v) + w) = c.run v)
    (he' : ∀ v ∈ Ico (0 : ℝ) 1, pt (Complex.exp (l' v) + w) = d.run v)
    {s s' t t' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) {τ τ' : ℝ → ℝ}
    (hτ : StrictMonoOn τ (Ico s 1)) (hb : BijOn τ (Ico s 1) (Ici t))
    (hτ' : StrictMonoOn τ' (Ico s' 1)) (hb' : BijOn τ' (Ico s' 1) (Ici t')) (N N' : ℤ)
    (ht : ∀ v ∈ Ico s 1, l v = deckLine a N (τ v))
    (ht' : ∀ v ∈ Ico s' 1, l' v = deckLine a N' (τ' v))
    {m1 m2 : ℝ} (h1 : m1 ∈ Ioo (0 : ℝ) 1) (h2 : m2 ∈ Ioo (0 : ℝ) 1)
    (hm : c.part m1 1 = d.part m2 1) :
    l m1 - l' m2 = ((2 * Real.pi * (N - N' : ℤ) : ℝ) : ℂ) * I := by
  obtain ⟨e, hec, hem, he1, hmaps, hsur, hrun⟩ := tail_reparam hc hd h1 h2 hm
  have hJ : Ico m1 (1 : ℝ) ⊆ Ico 0 1 := Ico_subset_Ico_left h1.1.le
  have hmaps0 : MapsTo e (Ico m1 1) (Ico 0 1) :=
    fun v hv => Ico_subset_Ico_left h2.1.le (hmaps hv)
  obtain ⟨n, hn⟩ := N28_2.lift_const isPreconnected_Ico (hl.mono hJ)
    (show ContinuousOn (l' ∘ e) (Ico m1 1) from hl'.comp hec hmaps0) (fun v hv => by
      have h3 : pt (Complex.exp (l v) + w) = pt (Complex.exp (l' (e v)) + w) := by
        rw [he v (hJ hv), he' (e v) (hmaps0 hv), hrun v hv]
      exact add_right_cancel (OnePoint.coe_injective h3))
  obtain ⟨v1, hv1, hev1⟩ := hsur (show max s' m2 ∈ Ico m2 1 from
    ⟨le_max_right _ _, max_lt hs'.2 h2.2⟩)
  set v0 := max s v1 with hv0
  have hv0s : v0 ∈ Ico s 1 := ⟨le_max_left _ _, max_lt hs.2 hv1.2⟩
  have hv0m : v0 ∈ Ico m1 1 := ⟨hv1.1.trans (le_max_right _ _), hv0s.2⟩
  have hsubm : Ico v0 1 ⊆ Ico m1 1 := Ico_subset_Ico_left hv0m.1
  have hev0 : e v0 ∈ Ico s' 1 := by
    refine ⟨?_, (hmaps hv0m).2⟩
    calc s' ≤ max s' m2 := le_max_left _ _
      _ = e v1 := hev1.symm
      _ ≤ e v0 := hem.monotoneOn hv1 hv0m (le_max_right _ _)
  have heb : BijOn e (Ico v0 1) (Ico (e v0) 1) := by
    refine ⟨fun v hv => ⟨hem.monotoneOn hv0m (hsubm hv) hv.1, (hmaps (hsubm hv)).2⟩,
      hem.injOn.mono hsubm, fun y hy => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hsur (show y ∈ Ico m2 1 from ⟨(hmaps hv0m).1.trans hy.1, hy.2⟩)
    exact ⟨v, ⟨(hem.le_iff_le hv0m hv).1 hy.1, hv.2⟩, rfl⟩
  have hb2 : BijOn (τ' ∘ e) (Ico v0 1) (Ici (τ' (e v0))) := (bij_tail hτ' hb' hev0).comp heb
  have h0 : (2 * Real.pi * ((N - N' : ℤ) - n) : ℝ) = 0 := by
    refine shared_tail a ha (Ico v0 1) (nonempty_Ico.2 hv0s.2) τ (τ' ∘ e) _ _
      (bij_tail hτ hb hv0s) hb2 _ fun v hv => ?_
    have hvs : v ∈ Ico s 1 := Ico_subset_Ico_left hv0s.1 hv
    have h3 := hn v (hsubm hv)
    have h4 : e v ∈ Ico s' 1 := Ico_subset_Ico_left hev0.1 (heb.mapsTo hv)
    change l v = deck n (l' (e v)) at h3
    rw [ht v hvs, ht' (e v) h4] at h3
    simp only [deckLine, deck, fullTurn] at h3
    simp only [Function.comp_apply]
    push_cast at h3 ⊢
    linear_combination -h3
  have hnn : ((N - N' : ℤ) : ℝ) = n := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have := (mul_eq_zero.1 h0).resolve_left hpi
    linarith
  have h3 := hn m1 ⟨le_rfl, h1.2⟩
  change l m1 = deck n (l' (e m1)) at h3
  rw [he1] at h3
  rw [h3, hnn]
  simp only [deck, fullTurn]
  push_cast
  ring

end IGBlueprint.Lib.N34_4
