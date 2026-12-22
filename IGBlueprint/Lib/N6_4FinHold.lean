import IGBlueprint.Lib.N5_3FinHold

/-!
# Node 6.4: the resampling law of a holder

`Holder c s w` only says that the contact set of `c` with the shore has no interior. This is enough
for the resampling law of node 5.3 to exist (`resample_holder'`), and the law only depends on the
genuine side of the word (`holder_side`). Hence `holderDraw k w s b c` is the resampling law
(`holderDraw_eq`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace IGBlueprint.Lib.N6_4Fin
open IGBlueprint N6_6Region N5_3Fin
open N3_2 (law_factor heightOf height_cont)

variable {σ : Side} {c : Curve} {k b : ℝ} {w : Word}

theorem not_all_contacts' (hc : Good c) (hn : noRealInterval c σ) {a b : ℝ}
    (hab : a < b) (hb : b < 1) : ¬ Icc a b ⊆ contacts σ c := by
  intro h
  have hfin {t : ℝ} (ht : t ∈ Icc a b) : ∃ x : ℝ, 0 ≤ σ.sign * x ∧ c.run t = realPt x := by
    rcases shore_cases (h ht).2 with e | e
    · have h1 : c.run 1 = pole := hc.2.2.1
      exact ((ht.2.trans_lt hb).ne (hc.1 (h ht).1 (end_contacts (σ := σ) hc.2).2.1
        (e.trans h1.symm))).elim
    exact e
  obtain ⟨x, hx, ex⟩ := hfin (left_mem_Icc.2 hab.le)
  obtain ⟨y, hy, ey⟩ := hfin (right_mem_Icc.2 hab.le)
  have ho := contact_order hc (h (left_mem_Icc.2 hab.le)) (h (right_mem_Icc.2 hab.le)) hab
  simp only [Function.comp_apply, ex, ey] at ho
  have hsa {r : ℝ} (hr : 0 ≤ r) : |σ.sign * r| = r := by
    rw [abs_mul, abs_of_nonneg hr]; cases σ <;> norm_num [Side.sign]
  have hxy : |x| < |y| := by
    rcases lt_trichotomy |x| |y| with h' | h' | h'
    · exact h'
    · exact (ho.ne (by rw [abs_inj hx hy h'])).elim
    · exact (ho.not_gt (height_abs h')).elim
  have hs0 := N6_6Pocket.sign_ne_zero σ
  have hcont : ContinuousOn (heightOf ∘ c.run) (Icc a b) :=
    height_cont.comp (N17_2Window.continuous_run c).continuousOn (fun _ ht => shore_subset (h ht).2)
  have hsub : (fun r : ℝ => σ.sign * r) '' Ioo |x| |y| ⊆ c.realTrace ∩ σ.ray := by
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 < r := (abs_nonneg x).trans_lt hr.1
    have hrs : 0 < σ.sign * (σ.sign * r) := by
      rw [← mul_assoc, N6_6.sign_mul_self, one_mul]; exact hr0
    have hrc : realPt (σ.sign * r) ∈ shore σ := subset_closure ⟨_, hrs, rfl⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab.le hcont
      (show heightOf (realPt (σ.sign * r)) ∈ Icc _ _ from by
        simp only [Function.comp_apply, ex, ey]
        exact ⟨(height_abs (by rw [hsa hr0.le]; exact hr.1)).le,
          (height_abs (by rw [hsa hr0.le]; exact hr.2)).le⟩)
    exact ⟨⟨t, (h ht).1, height_inj (h ht).2 hrc he⟩, hrs⟩
  have hopen : IsOpen ((fun r : ℝ => σ.sign * r) '' Ioo |x| |y|) :=
    (Homeomorph.mulLeft₀ σ.sign hs0).isOpenMap _ isOpen_Ioo
  have hne : ((fun r : ℝ => σ.sign * r) '' Ioo |x| |y|).Nonempty := (nonempty_Ioo.2 hxy).image _
  have := interior_maximal hsub hopen
  rw [show interior (c.realTrace ∩ σ.ray) = ∅ from hn] at this
  exact hne.ne_empty (subset_empty_iff.1 this)

theorem gaps_dense' (hc : Good c) (hn : noRealInterval c σ) :
    unitInterval ⊆ closure (unitInterval \ contacts σ c) := by
  have key {a b : ℝ} (hab : a < b) (hb : b ≤ 1) : ∃ t ∈ Ioo a b, t ∉ contacts σ c := by
    obtain ⟨s, has, hsb⟩ := exists_between hab
    obtain ⟨u, hsu, hub⟩ := exists_between hsb
    by_contra! h
    exact not_all_contacts' hc hn hsu (hub.trans_le hb) fun t ht =>
      h t ⟨has.trans_le ht.1, ht.2.trans_lt hub⟩
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a := max 0 (t - ε)
  let b := min 1 (t + ε)
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith))
  obtain ⟨s, hs, hn⟩ := key hab (min_le_left _ _)
  obtain ⟨h0, hlo⟩ := max_lt_iff.mp hs.1
  obtain ⟨h1, hhi⟩ := lt_min_iff.mp hs.2
  exact ⟨s, ⟨⟨h0.le, h1.le⟩, hn⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩

theorem pasted' (hc : Good c) (hn : noRealInterval c σ) {Y : Disks σ c → Curve}
    (hY : ∀ i, Piece c i (Y i)) : Pasted c (pastedPath hc hY) σ := by
  refine ⟨pasted_chord hc hY, pasted_simple hc hY, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hz⟩
    rw [pasted_trace]
    exact ⟨x, hx, paste_contact hc ⟨hx, subset_closure hz⟩⟩
  · intro p hp hs
    refine ⟨?_, ?_⟩
    · obtain ⟨he, hx⟩ := ends_pasted (Y := Y) hc hp hs
      obtain ⟨ha, hb⟩ := left_contacts hp hs
      rw [he, hx]
      exact pasted_precedes hc hY ha.1 hb.1 hp.2.1.le
    · rw [between_pasted hc hY hp hs]
      exact (hY (diskOf hp hs)).2.2.2
  · intro p q hp hs hq ht h
    rw [(ends_pasted (Y := Y) hc hp hs).2, (ends_pasted (Y := Y) hc hq ht).1]
    exact pasted_precedes hc hY (left_contacts hp hs).2.1 (left_contacts hq ht).1.1 h
  · rw [pasted_trace]
    rintro _ ⟨x, hx, rfl⟩
    refine closure_mono ?_ (((paste_cont hc hY x hx).mono sdiff_subset).mem_closure_image
      (gaps_dense' hc hn hx))
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨p, hp, hs, hu⟩ := interval_exists hc ht.1 ht.2
    refine mem_iUnion₂.mpr ⟨p, ⟨hp, hs⟩, ?_⟩
    rw [between_pasted hc hY hp hs, in_pasted hc hY hp hs]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hu)

theorem resample_holder' (hk : ordinary k) (hc : Good c) (hw : w.legal) (hb : -2 < b)
    (hn : noRealInterval c σ) : HolderLaw k w σ b c (resample k w b σ hc) := by
  have := countable_disks (σ := σ) hc
  have : ∀ i : Disks σ c, IsProbabilityMeasure (armLaw k w b i) := prob_arm hk.1 hw hb
  have hP : IsProbabilityMeasure (armProd k w b σ c) := by unfold armProd; infer_instance
  have hG := measurable_glue (σ := σ) hc
  have hgood := ae_pieces (σ := σ) hk hc hw hb
  have he (p : Pocket) (hp : p.ofChord c) (hs : p.side = σ) :
      (fun Y => pullArc p (Y (diskOf hp hs))) =ᵐ[armProd k w b σ c] p.branch ∘ glue hc := by
    filter_upwards [hgood] with Y hY
    exact (glue_branch hc hY hp hs).symm
  have hread (p : Pocket) (hp : p.ofChord c) (hs : p.side = σ) {v : Word} (hl : v.legal)
      (hv : p.readsWord w v b) :
      HasLawOn (armProd k w b σ c) (fun Y => pullArc p (Y (diskOf hp hs))) (chordal k v) := by
    have h := pullArc_law hk hc hw hb hp hs hl hv
    have hm' := measurable_pi_apply (X := fun _ : Disks σ c => Curve) (diskOf hp hs)
    rw [← Measure.infinitePi_map_eval (armLaw (c := c) (σ := σ) k w b) (diskOf hp hs)] at h
    exact ⟨h.1.comp_aemeasurable hm'.aemeasurable,
      (AEMeasurable.map_map_of_aemeasurable h.1 hm'.aemeasurable).symm.trans h.2⟩
  have hl (p : Pocket) (hp : p.ofChord c) (hs : p.side = σ) {v : Word} (hl : v.legal)
      (hv : p.readsWord w v b) : HasLawOn (resample k w b σ hc) p.branch (chordal k v) :=
    law_factor hG (hread p hp hs hl hv) (he p hp hs)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 hP, ?_, ?_, ?_⟩
  · apply AeFactor.ae_map_of_ae hG
    filter_upwards [hgood] with Y hY
    rw [glue_eq hc hY]
    exact pasted' hc hn hY
  · intro p hp hs
    obtain ⟨v, h1, h2⟩ := pocket_word hp hw hb
    exact ⟨v, h2, hl p hp hs h1 h2⟩
  · intro n p hp hi
    have hae (i : Fin n) : AEMeasurable (p i).branch (resample k w b σ hc) := by
      obtain ⟨v, h1, h2⟩ := pocket_word (hp i).1 hw hb
      exact (hl _ (hp i).1 (hp i).2 h1 h2).1
    refine N3_2.across_factor hG hae ?_ fun i => he _ (hp i).1 (hp i).2
    let j := fun i => diskOf (hp i).1 (hp i).2
    have hj : Function.Injective j := fun _ _ he => hi (congrArg Subtype.val he)
    have h : iIndepFun (fun i (Y : Disks σ c → Curve) => Y i) (armProd k w b σ c) :=
      iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
    refine (h.precomp hj).comp₀ (fun i => pullArc (p i))
      (fun i => (measurable_pi_apply (j i)).aemeasurable) ?_
    intro i
    rw [armProd, Measure.infinitePi_map_eval]
    obtain ⟨v, h1, h2⟩ := pocket_word (hp i).1 hw hb
    exact (pullArc_law hk hc hw hb (hp i).1 (hp i).2 h1 h2).1

/-! ### Only the genuine side of the word matters -/

/-- The word with the marks of one side only. -/
def sideW : Side → Word → Word
  | .left, w => ⟨w.left, []⟩
  | .right, w => ⟨[], w.right⟩

theorem cum_sideW (s : Side) (w : Word) (r : ℝ) : (sideW s w).cum s r = w.cum s r := by
  cases s <;> rfl

theorem legal_sideW {s : Side} {w : Word} (hw : w.ordered)
    (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) : (sideW s w).legal := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  cases s with
  | left =>
    refine ⟨⟨h1, h2, fun i => i.elim0, fun i => i.elim0⟩, fun s r hr => ?_⟩
    cases s with
    | left => exact hl r hr
    | right =>
      have : (sideW .left w).cum .right r = 0 := rfl
      rw [this]; norm_num
  | right =>
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, h3, h4⟩, fun s r hr => ?_⟩
    cases s with
    | right => exact hl r hr
    | left =>
      have : (sideW .right w).cum .left r = 0 := rfl
      rw [this]; norm_num

theorem holder_side (s : Side) (w : Word) (P : Measure Curve) :
    HolderLaw k w s b c P ↔ HolderLaw k (sideW s w) s b c P := by
  have h : ∀ (p : Pocket) (v : Word), p.side = s →
      (p.readsWord w v b ↔ p.readsWord (sideW s w) v b) := by
    rintro p v rfl
    have e : ∀ x, p.read w x = p.read (sideW p.side w) x := fun x => (cum_sideW _ _ _).symm
    simp only [Pocket.readsWord, e]
  unfold HolderLaw
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact forall_congr' fun p => forall_congr' fun _ => forall_congr' fun hs =>
    exists_congr fun v => and_congr_left fun _ => h p v hs

theorem holder_draw {s : Side} (hk : flowing k) (hw : w.ordered)
    (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) (hb : -2 < b) (hc : Holder c s w) :
    HolderLaw k w s b c (holderDraw k w s b c) ∧
      holderDraw k w s b c = resample k (sideW s w) b s ⟨hc.1, hc.2.1⟩ := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hlw := legal_sideW hw hl
  have h1 := (holder_side s w _).2 (resample_holder' hk' ⟨hc.1, hc.2.1⟩ hlw hb hc.2.2.1)
  have h2 : HolderLaw k w s b c (holderDraw k w s b c) := Classical.epsilon_spec ⟨_, h1⟩
  exact ⟨h2, holder_unique hk' ⟨hc.1, hc.2.1⟩ hlw hb ((holder_side s w _).1 h2)⟩

end IGBlueprint.Lib.N6_4Fin
