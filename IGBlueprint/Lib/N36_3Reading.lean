import IGBlueprint.Lib.N36_3Probe
import IGBlueprint.Lib.N36_3Count

/-!
# Node 36.3: what the other probes of a birth domain read

`ProbeReading` is deterministic given: valid branches ending at their targets, `PairAgree` for
every pair of probes, and a continuous gap that returns to an end at arbitrarily late times
(`probeReading_of_pairs`). A probe `q` of a birth domain reaches the birth point on the stem and
starts an excursion there. The arcs of the loop either stay on that excursion, or leave it when
`q` is cut off, and then they lie in the closure of one far component (IG.tex 17417-17447).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

variable (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField)

/-- The data read by the probe `q` of the birth domain of the turn `a`, for the loop `l`. -/
def ProbeData (a : Excursion) (q : ℕ) (l : Curve) (β stop : ℝ≥0) (F : Set Sph) : Prop :=
  rdPc K w z h q 0 β = stemAt K w z h a ∧
  (∃ β1 t1, β < β1 ∧ a.s < t1 ∧ t1 ≤ a.t ∧
    rdPc K w z h q β β1 = rdPc K w z h a.index a.s t1) ∧
  excur (radialTarget K w (z q) h) i β stop ∧
  (F = ∅ ∨ IsBranchDom K w z h F ∧ ∃ τ m, β < τ ∧ τ ≤ stop ∧ (∀ t < τ, rdConn K w z h q m t) ∧
    ¬ rdConn K w z h q m τ ∧ F = rdCmp K w z h q τ (pt (z m)) ∧ pt (z m) ∈ F) ∧
  Metric.diam (toDisk '' l.trace) ≤
    Metric.diam (diskPath K w z h q '' Icc β stop) + Metric.diam (toDisk '' F)

/-- Two nested sets, each in `E` and the closure of a component of the complement of `E` that it
meets, have the same component. -/
theorem rd_sameComp {E A A' : Set Sph} (hF : IsOpen (half \ E)) {x x' : Sph}
    (hA : A ⊆ E ∪ closure (connectedComponentIn (half \ E) x))
    (hA' : A' ⊆ E ∪ closure (connectedComponentIn (half \ E) x'))
    (hm : (A ∩ connectedComponentIn (half \ E) x).Nonempty)
    (hm' : (A' ∩ connectedComponentIn (half \ E) x').Nonempty)
    (hn : A ⊆ A' ∨ A' ⊆ A) :
    connectedComponentIn (half \ E) x = connectedComponentIn (half \ E) x' := by
  have key : ∀ (B B' : Set Sph) (y y' : Sph),
      B' ⊆ E ∪ closure (connectedComponentIn (half \ E) y') →
      (B ∩ connectedComponentIn (half \ E) y).Nonempty → B ⊆ B' →
      connectedComponentIn (half \ E) y = connectedComponentIn (half \ E) y' := by
    rintro B B' y y' hB' ⟨c, hcB, hcC⟩ hBB
    have hcF := connectedComponentIn_subset _ _ hcC
    have h1 := (hB' (hBB hcB)).resolve_left hcF.2
    rw [connectedComponentIn_eq hcC, ← component_eq_of_mem_closure hF hcF h1]
  rcases hn with c | c
  · exact key A A' x x' hA' hm c
  · exact (key A' A x' x hA hm' c).symm

/-- The shorter of two prefixes of one curve is a prefix of the longer. -/
theorem rd_prefixTotal {p q c : Curve} (hp : p.Prefix c) (hq : q.Prefix c) :
    p.Prefix q ∨ q.Prefix p := by
  have key : ∀ t t' : ℝ, t ∈ unitInterval → t' ∈ unitInterval → t ≤ t' →
      (c.part 0 t).Prefix (c.part 0 t') := by
    intro t t' ht ht' htt
    have hu : t / t' ∈ unitInterval := ⟨div_nonneg ht.1 ht'.1, div_le_one_of_le₀ htt ht'.1⟩
    refine ⟨t / t', hu, ?_⟩
    have e : t' * (t / t') = t := by
      rcases eq_or_ne t' 0 with h0 | h0
      · rw [h0, zero_mul]
        exact le_antisymm ht.1 (h0 ▸ htt) |>.symm ▸ rfl
      · exact mul_div_cancel₀ _ h0
    rw [N1_1.part_part c ht' hu, e]
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨t', ht', rfl⟩ := hq
  rcases le_total t t' with a | a
  · exact Or.inl (key t t' ht ht' a)
  · exact Or.inr (key t' t ht' ht a)

theorem rd_prefixTrans {p q c : Curve} (hp : p.Prefix q) (hq : q.Prefix c) : p.Prefix c := by
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨t, ht, rfl⟩ := hq
  exact ⟨t * u, unitInterval.mul_mem ht hu, (N1_1.part_part c ht hu).symm⟩

theorem rd_data (hQ : ∀ n m, z n ≠ z m → PairAgree K w i h (z n) (z m))
    (hz : inHalf z) (hr : ∀ n, RdOk K w z h n)
    (hG : ∀ n, Continuous (fun s => gapAt (radialTarget K w (z n) h) i s) ∧
      ∀ s, ∃ t, s ≤ t ∧ rdEnds K w i z h n t)
    (a : Excursion) (ha : occursAt K w i z h a) (l : Curve) (hl : completesAt K w i z h a l)
    (q : ℕ) (hq : pt (z q) ∈ birthDom K w z h a) :
    ∃ β stop F, ProbeData K w i z h a q l β stop F := by
  have hrb : ∀ n, (radialTarget K w (z n) h).life = ⊤ ∧ (radialTarget K w (z n) h).valid :=
    fun n => ⟨(hr n).1, (hr n).2.1⟩
  have hfull : (0 : ℝ) < fullTurn := by
    unfold fullTurn
    positivity
  set p := a.index with hp
  obtain ⟨hst, hends, hint⟩ := ha
  have hEs : rdEnds K w i z h p a.s := hends.imp And.left And.left
  have hEt : rdEnds K w i z h p a.t := (hends.symm.imp And.right And.right)
  have hD : birthDom K w z h a = rdCmp K w z h p a.s (pt (z p)) :=
    rd_birthDom K w z h hz hr p a.s a.t
  have hq0 : rdConn K w z h p q a.s := by
    rw [hD] at hq
    exact hq
  obtain ⟨t0, ht0, hq1⟩ := rd_connOpen K w z h hz hr p q hq0
  obtain ⟨m0, hm1, hm2⟩ := exists_between hst
  set t1 := min t0 m0 with ht1
  have hst1 : a.s < t1 := lt_min ht0 hm1
  have ht1t : t1 < a.t := (min_le_right _ _).trans_lt hm2
  obtain ⟨σ, hσ0, hσm, hσi, hσimg, hσpc, hσg⟩ := rd_match K w i z h hQ hz hr p q
    (rd_connAnti K w z h hz hr p q (min_le_left _ _ : t1 ≤ t0) hq1)
  set β := σ a.s with hβ
  set β1 := σ t1 with hβ1
  have hstem : rdPc K w z h q 0 β = stemAt K w z h a := by
    have h1 := hσpc 0 a.s bot_le hst1.le
    rw [hσ0] at h1
    exact h1
  have hfirst : rdPc K w z h q β β1 = rdPc K w z h p a.s t1 := hσpc a.s t1 hst1.le le_rfl
  have hEβ : rdEnds K w i z h q β := (hσg a.s hst1.le).1.1 hEs
  have hMβ : ∀ x, β < x → x ≤ β1 → rdMid K w i z h q x := by
    intro x hx1 hx2
    obtain ⟨s, hs, rfl⟩ := hσi a.s t1 hst1.le le_rfl x ⟨hx1.le, hx2⟩
    have hs1 : a.s < s := lt_of_le_of_ne hs.1 fun e => hx1.ne (by rw [hβ, e])
    exact (hσg s hs.2).2.1 (hint s ⟨hs1, hs.2.trans_lt ht1t⟩)
  have hββ : β < β1 := by
    refine lt_of_le_of_ne (hσm _ _ hst1.le le_rfl) fun e => ?_
    have h1 : rdMid K w i z h q β1 := (hσg t1 le_rfl).2.1 (hint t1 ⟨hst1, ht1t⟩)
    exact rd_not_mid K w i z h hEβ (e.symm ▸ h1)
  set R : Set ℝ≥0 := {x | β1 ≤ x ∧ rdEnds K w i z h q x} with hR
  have hRc : IsClosed R :=
    (isClosed_le continuous_const continuous_id).inter
      ((isClosed_eq (hG q).1 continuous_const).union (isClosed_eq (hG q).1 continuous_const))
  have hRn : R.Nonempty := (hG q).2 β1
  set stop := sInf R with hstop
  have hsR : stop ∈ R := hRc.csInf_mem hRn (OrderBot.bddBelow R)
  have hbs : β < stop := hββ.trans_le hsR.1
  have hMid : ∀ x, β < x → x < stop → rdMid K w i z h q x := by
    intro x hx1 hx2
    rcases le_or_gt x β1 with c | c
    · exact hMβ x hx1 c
    have hno : ∀ y ∈ Icc β1 x, ¬ rdEnds K w i z h q y := fun y hy he =>
      (notMem_of_lt_csInf (hy.2.trans_lt hx2) (OrderBot.bddBelow R)) ⟨hy.1, he⟩
    have h1 := hMβ β1 hββ le_rfl
    refine ⟨?_, ?_⟩
    · by_contra hn
      obtain ⟨y, hy, e⟩ := intermediate_value_Icc' c.le (hG q).1.continuousOn
        ⟨not_lt.1 hn, h1.1.le⟩
      exact hno y hy (Or.inl e)
    · by_contra hn
      obtain ⟨y, hy, e⟩ := intermediate_value_Icc c.le (hG q).1.continuousOn
        ⟨h1.2.le, not_lt.1 hn⟩
      exact hno y hy (Or.inr e)
  have hex : excur (radialTarget K w (z q) h) i β stop :=
    ⟨hbs, hEβ, hsR.2, fun x hx => hMid x hx.1 hx.2⟩
  set A : Set Sph := pos K w h (z q) '' Icc β stop with hA
  have hAc : IsClosed A := (isCompact_Icc.image (rd_cont K w z h hz hr q)).isClosed
  have htrβ : rdTr K w z h q β = rdTr K w z h p a.s := by
    have h1 := hσimg 0 a.s bot_le hst1.le
    rwa [hσ0] at h1
  -- what holds for every turn of the same birth
  have same : ∀ b, occursAt K w i z h b → sameBirthAt K w z h a b →
      rdConn K w z h q b.index β ∧
      (∀ t, β ≤ t → ∀ σ' : ℝ≥0 → ℝ≥0, σ' 0 = 0 → t ≤ t →
        rdPc K w z h b.index (σ' 0) (σ' β) = rdPc K w z h q 0 β → σ' β = b.s) := by
    intro b hb hs
    have hbb := birthDom_eq K w z h hz hrb a b hst hb.1.le hs
    refine ⟨?_, fun t ht σ' h0 _ e => ?_⟩
    · have htr : rdTr K w z h b.index b.s = rdTr K w z h p a.s := by
        have h1 := congrArg Curve.trace hs.1
        change (rdPc K w z h p 0 a.s).trace = (rdPc K w z h b.index 0 b.s).trace at h1
        rw [rd_pcTrace K w z h hz hr p (show (0 : ℝ≥0) ≤ _ from bot_le), rd_pcTrace K w z h hz hr b.index (show (0 : ℝ≥0) ≤ _ from bot_le)] at h1
        exact h1.symm
      have h2 : pt (z b.index) ∈ rdCmp K w z h p a.s (pt (z p)) := by
        have h3 : pt (z b.index) ∈ birthDom K w z h b := by
          rw [show birthDom K w z h b = rdCmp K w z h b.index b.s (pt (z b.index)) from
            rd_birthDom K w z h hz hr b.index b.s b.t]
          exact mem_connectedComponentIn (rd_target K w z h hz hr b.index b.s)
        rwa [← hbb, hD] at h3
      unfold rdConn rdCmp
      rw [htrβ, ← connectedComponentIn_eq hq0]
      exact h2
    · rw [h0] at e
      refine rd_pcInj K w z h hz hr b.index (e.trans (hstem.trans ?_))
      exact hs.1
  have matched : ∀ b, occursAt K w i z h b → sameBirthAt K w z h a b → ∀ t, β ≤ t →
      rdConn K w z h q b.index t → ∃ σ' : ℝ≥0 → ℝ≥0, σ' 0 = 0 ∧ σ' β = b.s ∧
        (∀ x y, x ≤ y → y ≤ t → σ' x ≤ σ' y) ∧
        (∀ x y, x ≤ y → y ≤ t → ∀ c ∈ Icc (σ' x) (σ' y), ∃ s ∈ Icc x y, σ' s = c) ∧
        (∀ x y, x ≤ y → y ≤ t →
          pos K w h (z b.index) '' Icc (σ' x) (σ' y) = pos K w h (z q) '' Icc x y) ∧
        ∀ s ≤ t, (rdEnds K w i z h q s ↔ rdEnds K w i z h b.index (σ' s)) ∧
          (rdMid K w i z h q s ↔ rdMid K w i z h b.index (σ' s)) := by
    intro b hb hs t ht hc
    obtain ⟨σ', h0, hm, hi, himg, hpc, hg⟩ := rd_match K w i z h hQ hz hr q b.index hc
    exact ⟨σ', h0, (same b hb hs).2 t ht σ' h0 le_rfl (hpc 0 β bot_le ht), hm, hi, himg, hg⟩
  have inner : ∀ b, occursAt K w i z h b → sameBirthAt K w z h a b → ∀ t, β ≤ t → t < stop →
      ∀ σ' : ℝ≥0 → ℝ≥0, σ' β = b.s →
      (∀ x y, x ≤ y → y ≤ t → ∀ c ∈ Icc (σ' x) (σ' y), ∃ s ∈ Icc x y, σ' s = c) →
      (∀ s ≤ t, (rdMid K w i z h q s ↔ rdMid K w i z h b.index (σ' s))) →
      b.s ≤ σ' t → σ' t < b.t := by
    intro b hb _ t ht hts σ' hβ' hi hg hle
    by_contra hn
    have hbt : b.t ∈ Icc (σ' β) (σ' t) := ⟨hβ' ▸ hb.1.le, not_lt.1 hn⟩
    obtain ⟨s, hs, e⟩ := hi β t ht le_rfl _ hbt
    have hsβ : β < s := by
      refine lt_of_le_of_ne hs.1 fun c => ?_
      rw [← c, hβ'] at e
      exact hb.1.ne e
    have h1 := (hg s hs.2).1 (hMid s hsβ (hs.2.trans_lt hts))
    rw [e] at h1
    exact rd_not_mid K w i z h (hb.2.1.symm.imp And.right And.right) h1
  -- a turn whose arc leaves the excursion is cut off before `stop`
  have cut : ∀ b, occursAt K w i z h b → sameBirthAt K w z h a b →
      ¬ (arcAt K w z h b).trace ⊆ A → ¬ rdConn K w z h q b.index stop := by
    intro b hb hs hbad hc
    refine hbad ?_
    obtain ⟨σ', h0, hβ', hm, hi, himg, hg⟩ := matched b hb hs stop hbs.le hc
    have hEb : rdEnds K w i z h b.index b.s := hb.2.1.imp And.left And.left
    have h1 : rdMid K w i z h b.index (σ' β1) := (hg β1 hsR.1).2.1 (hMβ β1 hββ le_rfl)
    have h2 : b.s < σ' β1 := by
      refine lt_of_le_of_ne (hβ' ▸ hm β β1 hββ.le hsR.1) fun e => ?_
      exact rd_not_mid K w i z h hEb (e.symm ▸ h1)
    have h3 : b.t ≤ σ' stop := by
      by_contra hn
      have h4 := hb.2.2 (σ' stop) ⟨h2.trans_le (hm _ _ hsR.1 le_rfl), not_le.1 hn⟩
      exact rd_not_mid K w i z h ((hg stop le_rfl).1.1 hsR.2) h4
    show (rdPc K w z h b.index b.s b.t).trace ⊆ A
    rw [rd_pcTrace K w z h hz hr b.index hb.1.le, hA, ← himg β stop hbs.le le_rfl, hβ']
    exact image_mono (Icc_subset_Icc le_rfl h3)
  have sep : ∀ b, occursAt K w i z h b → sameBirthAt K w z h a b →
      ¬ (arcAt K w z h b).trace ⊆ A →
      ∃ τ s' : ℝ≥0, β < τ ∧ τ ≤ stop ∧ (∀ t < τ, rdConn K w z h q b.index t) ∧
        ¬ rdConn K w z h q b.index τ ∧
        rdTr K w z h b.index s' = rdTr K w z h q τ ∧
        pos K w h (z b.index) s' ∈ pos K w h (z q) '' Icc β τ ∧
        (arcAt K w z h b).trace ⊆ pos K w h (z q) '' Icc β τ ∪
          closure (rdCmp K w z h q τ (pt (z b.index))) ∧
        ((arcAt K w z h b).trace ∩ rdCmp K w z h q τ (pt (z b.index))).Nonempty := by
    intro b hb hs hbad
    set n := b.index with hn
    set N : Set ℝ≥0 := {t | ¬ rdConn K w z h q n t} with hN
    have hNn : N.Nonempty := ⟨stop, cut b hb hs hbad⟩
    set τ := sInf N with hτ
    have hbefore : ∀ t < τ, rdConn K w z h q n t := fun t ht =>
      not_not.1 (notMem_of_lt_csInf ht (OrderBot.bddBelow N))
    have hcβ : rdConn K w z h q n β := (same b hb hs).1
    have hnτ : ¬ rdConn K w z h q n τ := by
      intro hc
      obtain ⟨t', ht', hc'⟩ := rd_connOpen K w z h hz hr q n hc
      refine (not_le.2 ht') (le_csInf hNn fun x hx => ?_)
      by_contra c
      exact hx (rd_connAnti K w z h hz hr q n (not_le.1 c).le hc')
    have hβτ : β < τ := by
      by_contra c
      exact hnτ (rd_connAnti K w z h hz hr q n (not_lt.1 c) hcβ)
    have hτs : τ ≤ stop := csInf_le (OrderBot.bddBelow N) (cut b hb hs hbad)
    set M : Set ℝ≥0 := {y | y ≤ b.t ∧ b.s ≤ y ∧ ∃ t, β ≤ t ∧ t < τ ∧
      rdTr K w z h n y = rdTr K w z h q t ∧
      pos K w h (z n) '' Icc b.s y = pos K w h (z q) '' Icc β t} with hM
    have hMt : ∀ t, β ≤ t → t < τ → ∃ y ∈ M,
        rdTr K w z h n y = rdTr K w z h q t ∧
        pos K w h (z n) '' Icc b.s y = pos K w h (z q) '' Icc β t := by
      intro t ht htτ
      obtain ⟨σ', h0, hβ', hm, hi, himg, hg⟩ := matched b hb hs t ht (hbefore t htτ)
      have h1 : b.s ≤ σ' t := hβ' ▸ hm β t ht le_rfl
      have h2 := inner b hb hs t ht (htτ.trans_le hτs) σ' hβ' hi (fun s hs => (hg s hs).2) h1
      have e1 : rdTr K w z h n (σ' t) = rdTr K w z h q t := by
        have h3 := himg 0 t bot_le le_rfl
        rwa [h0] at h3
      have e2 : pos K w h (z n) '' Icc b.s (σ' t) = pos K w h (z q) '' Icc β t := by
        have h3 := himg β t ht le_rfl
        rwa [hβ'] at h3
      exact ⟨σ' t, ⟨h2.le, h1, t, ht, htτ, e1, e2⟩, e1, e2⟩
    have hMne : M.Nonempty := by
      obtain ⟨y, hy, -⟩ := hMt β le_rfl hβτ
      exact ⟨y, hy⟩
    have hMb : BddAbove M := ⟨b.t, fun y hy => hy.1⟩
    set s' := sSup M with hs'
    have hbs' : b.s ≤ s' := by
      obtain ⟨y, hy⟩ := hMne
      exact hy.2.1.trans (le_csSup hMb hy)
    have hcl : IsClosed (pos K w h (z q) '' Icc β τ) :=
      (isCompact_Icc.image (rd_cont K w z h hz hr q)).isClosed
    have h1 : pos K w h (z n) '' Icc b.s s' ⊆ pos K w h (z q) '' Icc β τ := by
      have hlt : pos K w h (z n) '' Ico b.s s' ⊆ pos K w h (z q) '' Icc β τ := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hMne hx.2
        obtain ⟨-, -, t, -, htτ, -, e2⟩ := hy
        have h2 : pos K w h (z n) x ∈ pos K w h (z q) '' Icc β t :=
          e2 ▸ mem_image_of_mem _ ⟨hx.1, hxy.le⟩
        exact image_mono (Icc_subset_Icc le_rfl htτ.le) h2
      rcases hbs'.lt_or_eq with c | c
      · rw [← closure_Ico c.ne]
        exact (image_closure_subset_closure_image (rd_cont K w z h hz hr n)).trans
          (closure_minimal hlt hcl)
      · obtain ⟨y, hy, -, e2⟩ := hMt β le_rfl hβτ
        have hys : y = b.s := le_antisymm (c.symm ▸ le_csSup hMb hy) hy.2.1
        rw [← c, ← hys, hys]
        rw [hys] at e2
        rw [e2]
        exact image_mono (Icc_subset_Icc le_rfl hβτ.le)
    have htr : rdTr K w z h n s' = rdTr K w z h q τ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        rcases le_total x b.s with c | c
        · obtain ⟨y, hy, e1, -⟩ := hMt β le_rfl hβτ
          have h2 : pos K w h (z n) x ∈ rdTr K w z h q β :=
            e1 ▸ mem_image_of_mem _ ⟨hx.1, c.trans hy.2.1⟩
          exact image_mono (Icc_subset_Icc le_rfl hβτ.le) h2
        · exact image_mono (Icc_subset_Icc bot_le le_rfl)
            (h1 (mem_image_of_mem _ ⟨c, hx.2⟩))
      · have hlt : pos K w h (z q) '' Ico 0 τ ⊆ rdTr K w z h n s' := by
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨y, hy, e1, -⟩ := hMt (max x β) (le_max_right _ _) (max_lt hx.2 hβτ)
          have h2 : pos K w h (z q) x ∈ rdTr K w z h n y :=
            e1.symm ▸ mem_image_of_mem _ ⟨hx.1, le_max_left _ _⟩
          exact image_mono (Icc_subset_Icc le_rfl (le_csSup hMb hy)) h2
        have h0τ : (0 : ℝ≥0) ≠ τ := (bot_le.trans_lt hβτ).ne
        show pos K w h (z q) '' Icc 0 τ ⊆ _
        rw [← closure_Ico h0τ]
        exact (image_closure_subset_closure_image (rd_cont K w z h hz hr q)).trans
          (closure_minimal hlt (rd_trClosed K w z h hz hr n s'))
    have hcmp : rdCmp K w z h n s' (pt (z n)) = rdCmp K w z h q τ (pt (z n)) := by
      unfold rdCmp
      rw [htr]
    have harc : (arcAt K w z h b).trace = pos K w h (z n) '' Icc b.s b.t :=
      rd_pcTrace K w z h hz hr n hb.1.le
    refine ⟨τ, s', hβτ, hτs, hbefore, hnτ, htr, h1 (mem_image_of_mem _ ⟨hbs', le_rfl⟩), ?_, ?_⟩
    · rw [harc]
      rintro _ ⟨x, hx, rfl⟩
      rcases le_total x s' with c | c
      · exact Or.inl (h1 (mem_image_of_mem _ ⟨hx.1, c⟩))
      · exact Or.inr (hcmp ▸ rd_past K w z h hz hr n c)
    · have hsb : s' < b.t := by
        by_contra c
        refine hbad ?_
        rw [harc]
        exact ((image_mono (Icc_subset_Icc le_rfl (not_lt.1 c))).trans h1).trans
          (image_mono (Icc_subset_Icc le_rfl hτs))
      obtain ⟨x, hx, hm⟩ := rd_new K w z h hz hr n hsb
      exact ⟨_, harc ▸ mem_image_of_mem _ ⟨hbs'.trans hx.1, hx.2⟩, hcmp ▸ hm⟩
  have arcsNested : ∀ b b', occursAt K w i z h b → sameBirthAt K w z h a b →
      occursAt K w i z h b' → sameBirthAt K w z h a b' →
      (arcAt K w z h b).trace ⊆ (arcAt K w z h b').trace ∨
        (arcAt K w z h b').trace ⊆ (arcAt K w z h b).trace := by
    intro b b' hb hs hb' hs'
    exact (rd_prefixTotal (hl.2.2.1 b hb hs) (hl.2.2.1 b' hb' hs')).imp
      trace_prefix_subset trace_prefix_subset
  -- the arcs that leave the excursion share the cut time and the far component
  have noEarlier : ∀ b b', occursAt K w i z h b → sameBirthAt K w z h a b →
      occursAt K w i z h b' → sameBirthAt K w z h a b' →
      ∀ τ τ' : ℝ≥0, β < τ → τ' ≤ stop → τ < τ' →
      ¬ rdConn K w z h q b.index τ → (∀ t < τ', rdConn K w z h q b'.index t) →
      pt (z b.index) ∈ half \ rdTr K w z h q τ →
      (arcAt K w z h b).trace ⊆ pos K w h (z q) '' Icc β τ ∪
          closure (rdCmp K w z h q τ (pt (z b.index))) →
      ((arcAt K w z h b).trace ∩ rdCmp K w z h q τ (pt (z b.index))).Nonempty → False := by
    intro b b' hb hs hb' hs' τ τ' hβτ hτ's hττ hnc hc' htar hsub hmeet
    have hcn : rdConn K w z h q b'.index τ := hc' τ hττ
    have hW : rdCmp K w z h q τ (pt (z b'.index)) = rdCmp K w z h q τ (pt (z q)) :=
      (connectedComponentIn_eq hcn).symm
    obtain ⟨t, htτ, htτ'⟩ := exists_between hττ
    obtain ⟨c, h0, hb'c⟩ := matched b' hb' hs' τ hβτ.le hcn
    obtain ⟨hcβ, -, -, himg, -⟩ := hb'c
    have hcτ : rdTr K w z h b'.index (c τ) = rdTr K w z h q τ := by
      have h1 := himg 0 τ bot_le le_rfl
      rwa [h0] at h1
    have hbr : (arcAt K w z h b').trace ⊆
        rdTr K w z h q τ ∪ closure (rdCmp K w z h q τ (pt (z b'.index))) := by
      change (rdPc K w z h b'.index b'.s b'.t).trace ⊆ _
      rw [rd_pcTrace K w z h hz hr b'.index hb'.1.le]
      rintro _ ⟨x, -, rfl⟩
      rcases le_total x (c τ) with d | d
      · exact Or.inl (hcτ ▸ mem_image_of_mem _ ⟨bot_le, d⟩)
      · refine Or.inr ?_
        have h1 := rd_past K w z h hz hr b'.index d
        unfold rdCmp at h1 ⊢
        rwa [hcτ] at h1
    have hmeet' : ((arcAt K w z h b').trace ∩
        rdCmp K w z h q τ (pt (z b'.index))).Nonempty := by
      obtain ⟨x, hx, hm⟩ := rd_new K w z h hz hr q htτ
      refine ⟨pos K w h (z q) x, ?_, hW ▸ hm⟩
      have hβt : β ≤ t := hβτ.le.trans htτ.le
      obtain ⟨d, hd0, hdβ, hdm, hdi, hdimg, hdg⟩ := matched b' hb' hs' t hβt (hc' t htτ')
      have h1 : b'.s ≤ d t := hdβ ▸ hdm β t hβt le_rfl
      have h2 := inner b' hb' hs' t hβt (htτ'.trans_le hτ's) d hdβ hdi
        (fun s hs => (hdg s hs).2) h1
      have h3 : pos K w h (z q) x ∈ pos K w h (z b'.index) '' Icc b'.s (d t) := by
        have h4 := hdimg β t hβt le_rfl
        rw [hdβ] at h4
        rw [h4]
        exact mem_image_of_mem _ ⟨hβτ.le.trans hx.1, hx.2⟩
      change _ ∈ (rdPc K w z h b'.index b'.s b'.t).trace
      rw [rd_pcTrace K w z h hz hr b'.index hb'.1.le]
      exact image_mono (Icc_subset_Icc le_rfl h2.le) h3
    have hsub' : (arcAt K w z h b).trace ⊆
        rdTr K w z h q τ ∪ closure (rdCmp K w z h q τ (pt (z b.index))) :=
      hsub.trans (union_subset_union_left _ (image_mono (Icc_subset_Icc bot_le le_rfl)))
    have e := rd_sameComp (rd_open K w z h hz hr q τ) hsub' hbr hmeet hmeet'
      (arcsNested b b' hb hs hb' hs')
    refine hnc ?_
    have h1 : pt (z b.index) ∈ rdCmp K w z h q τ (pt (z b.index)) :=
      mem_connectedComponentIn htar
    unfold rdConn
    change pt (z b.index) ∈ rdCmp K w z h q τ (pt (z q))
    rw [← hW]
    unfold rdCmp at e ⊢
    exact e ▸ h1
  set Bad : Excursion → Prop := fun b => occursAt K w i z h b ∧ sameBirthAt K w z h a b ∧
    ¬ (arcAt K w z h b).trace ⊆ A with hBad
  have cover : ∀ F : Set Sph, IsClosed (A ∪ closure F) →
      (∀ b, Bad b → (arcAt K w z h b).trace ⊆ A ∪ closure F) →
      l.trace ⊆ A ∪ closure F := by
    intro F hF hbad
    refine trace_subset_of_strict hF hl.2.1 fun p' hp' => ?_
    obtain ⟨b, hb, hs, hpre⟩ := hl.2.2.2 p' hp'
    refine (trace_prefix_subset hpre).trans ?_
    by_cases c : (arcAt K w z h b).trace ⊆ A
    · exact c.trans subset_union_left
    · exact hbad b ⟨hb, hs, c⟩
  have hAhalf : A ⊆ closure half := by
    rintro _ ⟨x, -, rfl⟩
    have h1 := rd_past K w z h hz hr q (bot_le : (0 : ℝ≥0) ≤ x)
    exact closure_mono ((connectedComponentIn_subset _ _).trans diff_subset) h1
  have hApath : toDisk '' A = diskPath K w z h q '' Icc β stop := by
    rw [hA, image_image]
    rfl
  by_cases hex' : ∃ b, Bad b
  swap
  · refine ⟨β, stop, ∅, hstem, ⟨β1, t1, hββ, hst1, ht1t.le, hfirst⟩, hex, Or.inl rfl, ?_⟩
    have h1 := cover ∅ (by rw [closure_empty, union_empty]; exact hAc)
      (fun b hb => absurd ⟨b, hb⟩ hex')
    rw [closure_empty, union_empty] at h1
    rw [image_empty, Metric.diam_empty, add_zero, ← hApath]
    exact Metric.diam_mono (image_mono h1) (isBounded_toDisk hAhalf)
  obtain ⟨b0, hb0, hs0, hbad0⟩ := hex'
  obtain ⟨τ, s', hβτ, hτs, hbefore, hnτ, htr, hend, hsub0, hmeet0⟩ := sep b0 hb0 hs0 hbad0
  set V := rdCmp K w z h q τ (pt (z b0.index)) with hV
  have hVb : V = rdCmp K w z h b0.index s' (pt (z b0.index)) := by
    rw [hV]
    unfold rdCmp
    rw [htr]
  have hVdom : IsBranchDom K w z h V := by
    rw [hVb, ← rd_birthDom K w z h hz hr b0.index s' s']
    exact isBranchDom_birthDom K w z h hz _ (hrb b0.index) (hr b0.index).2.2
  have hVhalf : V ⊆ half := (connectedComponentIn_subset _ _).trans diff_subset
  have hclV : closure V ⊆ closure half := closure_mono hVhalf
  have htar0 : pt (z b0.index) ∈ half \ rdTr K w z h q τ :=
    htr ▸ rd_target K w z h hz hr b0.index s'
  have hall : ∀ b, Bad b → (arcAt K w z h b).trace ⊆ A ∪ closure V := by
    rintro b ⟨hb, hs, hbad⟩
    obtain ⟨τb, sb, hβτb, hτbs, hbefb, hnτb, htrb, -, hsubb, hmeetb⟩ := sep b hb hs hbad
    have htarb : pt (z b.index) ∈ half \ rdTr K w z h q τb :=
      htrb ▸ rd_target K w z h hz hr b.index sb
    have e : τb = τ := by
      rcases lt_trichotomy τb τ with c | c | c
      · exact (noEarlier b b0 hb hs hb0 hs0 τb τ hβτb hτs c hnτb hbefore htarb
          hsubb hmeetb).elim
      · exact c
      · exact (noEarlier b0 b hb0 hs0 hb hs τ τb hβτ hτbs c hnτ hbefb htar0
          hsub0 hmeet0).elim
    rw [e] at hsubb hmeetb
    have htrans : ∀ c : Excursion, (arcAt K w z h c).trace ⊆ pos K w h (z q) '' Icc β τ ∪
          closure (rdCmp K w z h q τ (pt (z c.index))) →
        (arcAt K w z h c).trace ⊆
          rdTr K w z h q τ ∪ closure (rdCmp K w z h q τ (pt (z c.index))) := fun c hc =>
      hc.trans (union_subset_union_left _ (image_mono (Icc_subset_Icc bot_le le_rfl)))
    have e2 : rdCmp K w z h q τ (pt (z b.index)) = V :=
      rd_sameComp (rd_open K w z h hz hr q τ) (htrans b hsubb) (htrans b0 hsub0) hmeetb hmeet0
        (arcsNested b b0 hb hs hb0 hs0)
    rw [e2] at hsubb
    exact hsubb.trans (union_subset_union_left _ (image_mono (Icc_subset_Icc le_rfl hτs)))
  refine ⟨β, stop, V, hstem, ⟨β1, t1, hββ, hst1, ht1t.le, hfirst⟩, hex,
    Or.inr ⟨hVdom, τ, b0.index, hβτ, hτs, hbefore, hnτ, rfl,
      mem_connectedComponentIn htar0⟩, ?_⟩
  have h1 := cover V (hAc.union isClosed_closure) hall
  have hmeetA : (toDisk '' A ∩ closure (toDisk '' V)).Nonempty := by
    have hx : pos K w h (z b0.index) s' ∈ closure V := by
      rw [hVb]
      exact rd_past K w z h hz hr b0.index le_rfl
    refine ⟨_, mem_image_of_mem _ (image_mono (Icc_subset_Icc le_rfl hτs) hend), ?_⟩
    exact (continuousOn_toDisk.mono hclV).image_closure (mem_image_of_mem _ hx)
  have hsubD : toDisk '' l.trace ⊆ toDisk '' A ∪ closure (toDisk '' V) := by
    refine (image_mono h1).trans ?_
    rw [image_union]
    exact union_subset_union_right _ (continuousOn_toDisk.mono hclV).image_closure
  have hbd : Bornology.IsBounded (toDisk '' A ∪ closure (toDisk '' V)) :=
    (isBounded_toDisk hAhalf).union (isBounded_toDisk (subset_closure.trans hclV)).closure
  refine (Metric.diam_mono hsubD hbd).trans ?_
  refine (Metric.diam_union' hmeetA).trans ?_
  rw [Metric.diam_closure, hApath]

theorem probeReading_of_pairs (hz : inHalf z) (hr : ∀ n, RdOk K w z h n)
    (hQ : ∀ n m, z n ≠ z m → PairAgree K w i h (z n) (z m))
    (hG : ∀ n, Continuous (fun s => gapAt (radialTarget K w (z n) h) i s) ∧
      ∀ s, ∃ t, s ≤ t ∧ rdEnds K w i z h n t) :
    ProbeReading K w i z h := by
  set P : Curve → ℕ → ℝ≥0 × ℝ≥0 × Set Sph → Prop := fun l q x =>
    ∃ a, occursAt K w i z h a ∧ completesAt K w i z h a l ∧
      ProbeData K w i z h a q l x.1 x.2.1 x.2.2 with hP
  set Dt : Curve → ℕ → ℝ≥0 × ℝ≥0 × Set Sph := fun l q => Classical.epsilon (P l q) with hDt
  have spec : ∀ l ∈ loopsAt K w i z h, ∀ q, pt (z q) ∈ domOf K w i z h l →
      P l q (Dt l q) := by
    intro l hl q hq
    have e : ∃ a, occursAt K w i z h a ∧ completesAt K w i z h a l := hl
    have hd : domOf K w i z h l = birthDom K w z h e.choose := dif_pos e
    rw [hd] at hq
    obtain ⟨ha, hc⟩ := e.choose_spec
    obtain ⟨β, stop, F, hdata⟩ := rd_data K w i z h hQ hz hr hG _ ha l hc q hq
    exact Classical.epsilon_spec (p := P l q) ⟨(β, stop, F), _, ha, hc, hdata⟩
  refine ⟨fun l q => (Dt l q).1, fun l q => (Dt l q).2.1, fun l q => (Dt l q).2.2,
    fun l hl q hq => ?_, fun l hl l' hl' hne q hq hq' => ?_⟩
  · obtain ⟨a, -, -, -, -, hex, hF, hd⟩ := spec l hl q hq
    exact ⟨hex, hF.imp_right And.left, hd⟩
  obtain ⟨a, ha, hc, hstem, ⟨β1, t1, hβ1, ht1, ht1a, hfirst⟩, hex, hF, -⟩ := spec l hl q hq
  obtain ⟨a', ha', hc', hstem', ⟨β1', t1', hβ1', ht1', ht1a', hfirst'⟩, hex', hF', -⟩ :=
    spec l' hl' q hq'
  set β := (Dt l q).1 with hβ
  set β' := (Dt l' q).1 with hβ'
  have hbirth : β ≠ β' := by
    intro e
    rw [← e] at hstem' hfirst' hβ1'
    have hst : stemAt K w z h a = stemAt K w z h a' := hstem.symm.trans hstem'
    set c := rdPc K w z h q β (min β1 β1') with hcdef
    have hcn : c.Nontrivial := rd_pcNontrivial K w z h hz hr q (lt_min hβ1 hβ1')
    have hca : c.Prefix (arcAt K w z h a) := by
      refine rd_prefixTrans (rd_pcPrefix K w z h hz hr q (le_min hβ1.le hβ1'.le)
        (min_le_left _ _)) ?_
      rw [hfirst]
      exact rd_pcPrefix K w z h hz hr a.index ht1.le ht1a
    have hca' : c.Prefix (arcAt K w z h a') := by
      refine rd_prefixTrans (rd_pcPrefix K w z h hz hr q (le_min hβ1.le hβ1'.le)
        (min_le_right _ _)) ?_
      rw [hfirst']
      exact rd_pcPrefix K w z h hz hr a'.index ht1'.le ht1a'
    have haa : sameBirthAt K w z h a a' := ⟨hst, c, hcn, hca, hca'⟩
    have key : ∀ (a a' : Excursion) (l l' : Curve), sameBirthAt K w z h a a' →
        completesAt K w i z h a l → completesAt K w i z h a' l' → l'.Prefix l := by
      intro a a' l l' haa hc hc'
      refine prefix_of_strict hc'.2.1 fun p hp => ?_
      obtain ⟨b, hb, hs, hpb⟩ := hc'.2.2.2 p hp
      obtain ⟨e0, p2, hn2, h2a, h2a'⟩ := haa
      obtain ⟨p1, hn1, h1a', h1b⟩ := hs.2
      have hsab : sameBirthAt K w z h a b := by
        refine ⟨e0.trans hs.1, ?_⟩
        rcases rd_prefixTotal h1a' h2a' with d | d
        · exact ⟨p1, hn1, rd_prefixTrans d h2a, h1b⟩
        · exact ⟨p2, hn2, h2a, rd_prefixTrans d h1b⟩
      exact rd_prefixTrans hpb (hc.2.2.1 b hb hsab)
    have haa' : sameBirthAt K w z h a' a := by
      obtain ⟨e1, p, hn, h1, h2⟩ := haa
      exact ⟨e1.symm, p, hn, h2, h1⟩
    exact hne (eq_of_prefix_prefix hc.2.1 (key a' a l' l haa' hc' hc) (key a a' l l' haa hc hc'))
  refine ⟨hbirth, ?_⟩
  have disj : ∀ (β β' stop stop' : ℝ≥0) (F F' : Set Sph), β < β' →
      excur (radialTarget K w (z q) h) i β stop → excur (radialTarget K w (z q) h) i β' stop' →
      (F = ∅ ∨ IsBranchDom K w z h F ∧ ∃ τ m, β < τ ∧ τ ≤ stop ∧
        (∀ t < τ, rdConn K w z h q m t) ∧ ¬ rdConn K w z h q m τ ∧
        F = rdCmp K w z h q τ (pt (z m)) ∧ pt (z m) ∈ F) →
      (F' = ∅ ∨ IsBranchDom K w z h F' ∧ ∃ τ m, β' < τ ∧ τ ≤ stop' ∧
        (∀ t < τ, rdConn K w z h q m t) ∧ ¬ rdConn K w z h q m τ ∧
        F' = rdCmp K w z h q τ (pt (z m)) ∧ pt (z m) ∈ F') →
      Disjoint F F' := by
    intro β β' stop stop' F F' hlt hex hex' hF hF'
    rcases hF with rfl | ⟨-, τ, m, hβτ, hτs, -, hn, rfl, hm⟩
    · exact empty_disjoint _
    rcases hF' with rfl | ⟨-, τ', m', hβτ', -, hc', -, rfl, -⟩
    · exact disjoint_empty _
    have hsb : stop ≤ β' := by
      by_contra c
      have hd := excur_disjoint i _ _ _ _ _ hex hex' hlt.ne
      obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min (not_le.1 c) hex'.1)
      exact disjoint_left.1 hd ⟨hlt.trans hx1, hx2.trans_le (min_le_left _ _)⟩
        ⟨hx1, hx2.trans_le (min_le_right _ _)⟩
    have hτβ : τ ≤ β' := hτs.trans hsb
    have mono : ∀ (s t : ℝ≥0) (y : Sph), s ≤ t → rdCmp K w z h q t y ⊆ rdCmp K w z h q s y :=
      fun s t y hst => connectedComponentIn_mono _
        (diff_subset_diff_right (image_mono (Icc_subset_Icc le_rfl hst)))
    have h1 : rdCmp K w z h q τ' (pt (z m')) ⊆ rdCmp K w z h q τ (pt (z q)) := by
      refine (mono β' τ' _ hβτ'.le).trans ?_
      have h2 : rdCmp K w z h q β' (pt (z m')) = rdCmp K w z h q β' (pt (z q)) :=
        (connectedComponentIn_eq (hc' β' hβτ')).symm
      rw [h2]
      exact mono τ β' _ hτβ
    refine disjoint_left.2 fun y hy hy' => hn ?_
    have e1 : rdCmp K w z h q τ (pt (z m)) = rdCmp K w z h q τ (pt (z q)) :=
      (connectedComponentIn_eq hy).trans (connectedComponentIn_eq (h1 hy')).symm
    show pt (z m) ∈ rdCmp K w z h q τ (pt (z q))
    rw [← e1]
    exact hm
  rcases lt_or_gt_of_ne hbirth with c | c
  · exact disj _ _ _ _ _ _ c hex hex' hF hF'
  · exact (disj _ _ _ _ _ _ c hex' hex hF' hF).symm

end IGBlueprint.Lib.N36_3
