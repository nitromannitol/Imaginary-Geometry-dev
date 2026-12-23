import IGBlueprint.Lib.N48_4FinFrn

/-!
# Node 48.4: the strip path runs through the lenses along their chords, and the clause `tiledLifts`

`Run.inward_eq`: the piece of the strip path between the first visits of the two ends of a lens is the chord of the lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ}
  {l l' : Lens} {P χ : ℝ → ℝ}

/-- The path is at a contact only once. -/
theorem Pst.once (hP : Pst T φ S f Z u w P) {y : ℝ} (hy : y ∈ Z) {r s : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (e : stp S r = lineArc f y) (e' : stp S s = lineArc f y) : r = s :=
  hP.anti.injOn hr hs (((hP.con r hr y hy).1 e).trans ((hP.con s hs y hy).1 e').symm)

/-- Two lenses of one component have the same ends. -/
theorem Str.twin (H : Str a c) (h : l.incident a c) (h' : l'.incident a c) (e : points l'.dom = points l.dom) :
    l'.room = l.room ∧ l'.entry = l.entry ∧ l'.exit = l.exit := by
  obtain ⟨s₀, s₁, t₀, t₁, C⟩ := H.cof h
  obtain ⟨s₀', s₁', t₀', t₁', C'⟩ := H.cof h'
  have hr : l'.room = l.room := congrArg (packed '' ·) e
  have hD : points l.dom = pk ⁻¹' InteractingSLE.WangWu.jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁') := by
    have h1 : pt '' (pk '' points l.dom) = pt '' InteractingSLE.WangWu.jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁') := by
      rw [← image_comp]; exact hr.symm.trans C'.room
    rw [← image_injective.2 (fun x y he => OnePoint.coe_injective he) h1, preimage_image_eq _ pk_injective]
  obtain ⟨rfl, rfl, -, -⟩ := H.cof_uniq C C'.cell hD
  exact ⟨hr, C'.en.trans C.en.symm, C'.ex.trans C.ex.symm⟩

namespace Run

variable (H : Run a c T B φ S) (W : Wal a c T f Z u w) (hP : Pst T φ S f Z u w P) (hX : Ck (strip S) (fun u => pt (stp S u)) χ)
include H W hP hX

theorem first_exit (hl : l ∈ T) : (strip S).firstTime {l.exit} = χ (Real.sigmoid (φ l 0)) := by
  rw [← H.stp_exit hl]
  refine hX.first_one (Ioo_subset_Icc_self (sig_mem _)) fun r hr e => ?_
  have e1 : stp S (Real.sigmoid (φ l 0)) = lineArc f (w l) := OnePoint.coe_injective ((H.stp_exit hl).trans (W.ex l hl))
  exact hP.once (W.wZ l hl) hr (Ioo_subset_Icc_self (sig_mem _)) ((OnePoint.coe_injective e).trans e1) e1

theorem first_entry (hl : l ∈ T) : (strip S).firstTime {l.entry} = χ (Real.sigmoid (φ l 1)) := by
  rw [← H.stp_entry hl]
  refine hX.first_one (Ioo_subset_Icc_self (sig_mem _)) fun r hr e => ?_
  have e1 : stp S (Real.sigmoid (φ l 1)) = lineArc f (u l) := OnePoint.coe_injective ((H.stp_entry hl).trans (W.en l hl))
  exact hP.once (W.uZ l hl) hr (Ioo_subset_Icc_self (sig_mem _)) ((OnePoint.coe_injective e).trans e1) e1

theorem interval_eq (hl : l ∈ T) : l.inInterval (strip S) = Icc (χ (Real.sigmoid (φ l 0))) (χ (Real.sigmoid (φ l 1))) := by
  unfold Lens.inInterval; rw [H.first_exit W hP hX hl, H.first_entry W hP hX hl]

/-- **The strip path runs through a lens along the chord of the lens.** -/
theorem inward_eq (hl : l ∈ T) : l.inward (strip S) = (B l).map (l.chart ∘ exchange) := by
  have hB := H.toBase
  have sI : ∀ x : ℝ, Real.sigmoid x ∈ Icc (0:ℝ) 1 := fun x => Ioo_subset_Icc_self (sig_mem x)
  set α := Real.sigmoid (φ l 0) with hα
  set β := Real.sigmoid (φ l 1) with hβ
  have hαβ : α < β := hB.sig_mono hl i0 i1 one_pos
  have hsub : Icc α β ⊆ Icc 0 1 := Icc_subset_Icc (sI _).1 (sI _).2
  have e1 : l.inward (strip S) = Curve.ofFun fun s => pt (stp S (α + (β - α) * s)) := by
    unfold Lens.inward Curve.between
    rw [H.first_exit W hP hX hl, H.first_entry W hP hX hl]
    exact N47_2Fin.part_of (G := fun u => pt (stp S u)) hαβ.le (hX.cont.mono hsub) (hX.mono.monotoneOn.mono hsub) fun t ht => hX.run t (hsub ht)
  rw [e1]
  have hd : 0 < β - α := by linarith
  refine (N62_7Fin.ofFun_reparam (φ := fun v => (Real.sigmoid (φ l v) - α) / (β - α)) ?_ ⟨?_, ?_, ?_⟩ fun v hv => ?_).symm
  · refine H.cF.comp (by fun_prop) fun s hs => hsub ⟨?_, ?_⟩
    · nlinarith [hs.1]
    · nlinarith [hs.2]
  · intro v hv v' hv' h
    refine div_le_div_of_nonneg_right (sub_le_sub_right (Real.sigmoid_monotone ((H.mono l hl).monotoneOn hv hv' h)) _) hd.le
  · intro v hv
    have g1 := Real.sigmoid_monotone ((H.mono l hl).monotoneOn i0 hv hv.1)
    have g2 := Real.sigmoid_monotone ((H.mono l hl).monotoneOn hv i1 hv.2)
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  · intro s hs
    rcases eq_or_ne s 0 with rfl | h0
    · exact ⟨0, i0, by simp [hα]⟩
    rcases eq_or_ne s 1 with rfl | h1
    · exact ⟨1, i1, div_self hd.ne'⟩
    have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hs.1 h0.symm, lt_of_le_of_ne hs.2 h1⟩
    obtain ⟨v, hv, e⟩ := hB.tile hl (s := α + (β - α) * s) ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩
    refine ⟨v, Ioo_subset_Icc_self hv, ?_⟩
    show (Real.sigmoid (φ l v) - α) / (β - α) = s
    rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
  · show pt (stp S (α + (β - α) * ((Real.sigmoid (φ l v) - α) / (β - α)))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    exact H.stp_lens hl hv

/-- The part of the path in a lens. -/
theorem inward_trace (hl : l ∈ T) : (l.inward (strip S)).trace ⊆ closure l.room ∧ (l.inward (strip S)).trace ∩ l.room ≠ ∅ := by
  have hB := H.toBase
  have hc : ContinuousOn (fun v => (l.chart ∘ exchange) ((B l).run v)) (Icc 0 1) :=
    (H.inc l hl).1.2.2.1.comp (N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run (B l))).continuousOn fun v hv => hB.mem_cl hl hv
  have ht : (l.inward (strip S)).trace = (fun v => (l.chart ∘ exchange) ((B l).run v)) '' Icc 0 1 := by
    rw [H.inward_eq W hP hX hl]; exact N5_2.trace_ofFun hc
  rw [ht]
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    exact (H.inc l hl).1.2.2.2.1.mapsTo (hB.mem_cl hl hv)
  · obtain ⟨v, hv, h⟩ := (H.ch l hl).hit
    refine Set.nonempty_iff_ne_empty.1 ⟨_, ⟨v, Ioo_subset_Icc_self hv, rfl⟩, ?_⟩
    exact (H.inc l hl).1.2.1 (N17_2Raw.mapsTo_exchange_half h)

end Run

/-- **The clause on the contacts and the lenses.** -/
theorem Run.tiled {p : Seed} {d : Walls} (H : Run (wallLines p d).1 (wallLines p d).2 T B φ S)
    (W : Wal (wallLines p d).1 (wallLines p d).2 T (wallLines p d).1.pos Z u w) (hP : Pst T φ S (wallLines p d).1.pos Z u w P)
    (hT : ∀ l ∈ T, l.occupied p d) : tiledLifts p d (strip S) := by
  obtain ⟨χ, hX⟩ := H.exists_ck
  have hB := H.toBase
  have sI : ∀ x : ℝ, Real.sigmoid x ∈ Icc (0:ℝ) 1 := fun x => Ioo_subset_Icc_self (sig_mem x)
  have la := H.str.la
  -- the lens at a time off the contacts
  have hoff : ∀ {z : Sph}, z ∉ (wallLines p d).1.packedLine.trace ∩ (wallLines p d).2.packedLine.trace → ∀ s ∈ Icc (0:ℝ) 1,
      pt (stp S s) = z → ∃ l ∈ T, ∃ v ∈ Ioo (0:ℝ) 1, Real.sigmoid (φ l v) = s := by
    intro z hz s hs e
    have inj : ∀ {y}, y ∈ Z → stp S s ≠ lineArc (wallLines p d).1.pos y := fun h e' =>
      hz (e ▸ e' ▸ (W.kon _ (W.Zs h)).2 h)
    rcases Icc_cases hs with rfl | rfl | h
    · exact absurd (by rw [stp_zero, lineArc_one]) (inj W.one)
    · exact absurd (by rw [stp_one, lineArc_zero]) (inj W.zero)
    · rcases H.cov (lt s) with ⟨l', hl', v, hv, e'⟩ | hz
      · exact ⟨l', hl', v, hv, by rw [e', sig_lt h]⟩
      · obtain ⟨y', hy', e'⟩ := W.hit _ hz
        exact absurd (by rw [stp_mid S h, e']) (inj hy')
  refine ⟨fun z hz => ?_, fun l hl => ?_, fun z hz => ?_, fun s t hs hst ht => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := packed_point la hz.1
    have hyZ := (W.kon y hy).1 hz
    obtain ⟨s, hs, e⟩ := H.covers W hP hy
    unfold Curve.visits
    rw [hX.times, show {u ∈ Icc (0:ℝ) 1 | pt (stp S u) = pt (lineArc (wallLines p d).1.pos y)} = {s} from ?_, image_singleton, encard_singleton]
    ext r
    constructor
    · rintro ⟨hr, e'⟩
      exact hP.once hyZ hr hs (OnePoint.coe_injective e') e
    · rintro rfl; exact ⟨hs, congrArg pt e⟩
  · obtain ⟨l', hl', e⟩ := H.all l hl.1
    obtain ⟨e1, e2, e3⟩ := H.str.twin hl.1 (H.inc l' hl') e
    have e4 : l.inward (strip S) = l'.inward (strip S) := by unfold Lens.inward; rw [e2, e3]
    rw [e4, ← e1, ← e2, ← e3]
    refine ⟨⟨?_, ?_, ?_⟩, H.inward_trace W hP hX hl'⟩
    · rw [hX.trace]; exact ⟨_, sI _, H.stp_exit hl'⟩
    · rw [hX.trace]; exact ⟨_, sI _, H.stp_entry hl'⟩
    · rw [H.first_exit W hP hX hl', H.first_entry W hP hX hl']
      exact hX.mono.monotoneOn (sI _) (sI _) (hB.sig_mono hl' i0 i1 one_pos).le
  · obtain ⟨hz1, hz2⟩ := hz
    rw [hX.trace] at hz1
    obtain ⟨s, hs, e⟩ := hz1
    obtain ⟨l, hl, v, hv, rfl⟩ := hoff hz2 s hs e
    have hr : z ∈ closure l.room := e ▸ H.stp_room hl (Ioo_subset_Icc_self hv)
    refine ⟨points l.dom, ⟨l, hT l hl, rfl, hr, ?_⟩, ?_⟩
    · rw [hX.times, H.interval_eq W hP hX hl]
      rintro _ ⟨s', ⟨hs', e'⟩, rfl⟩
      obtain ⟨l', hl', v', hv', rfl⟩ := hoff hz2 s' hs' e'
      have hr' : z ∈ closure l'.room := e' ▸ H.stp_room hl' (Ioo_subset_Icc_self hv')
      have := H.one l hl l' hl' (H.str.meet (H.inc l hl) (H.inc l' hl') hr hr' hz2)
      subst this
      have hvI := Ioo_subset_Icc_self hv'
      exact ⟨hX.mono.monotoneOn (sI _) (sI _) (hB.sig_mono hl i0 hvI hv'.1).le, hX.mono.monotoneOn (sI _) (sI _) (hB.sig_mono hl hvI i1 hv'.2).le⟩
    · rintro U ⟨l', hl', rfl, hr', -⟩
      exact H.str.meet hl'.1 (H.inc l hl) hr' hr hz2
  · obtain ⟨s₀, hs₀, rfl⟩ := hX.surj ⟨hs, hst.le.trans ht⟩
    obtain ⟨t₀, ht₀, rfl⟩ := hX.surj ⟨hs.trans hst.le, ht⟩
    have hst₀ := (hX.mono.lt_iff_lt hs₀ ht₀).1 hst
    obtain ⟨s', h1, h2⟩ := exists_between hst₀
    obtain ⟨t', h3, h4⟩ := exists_between h2
    have hs' : s' ∈ Ioo (0:ℝ) 1 := ⟨hs₀.1.trans_lt h1, h2.trans_le ht₀.2⟩
    have ht' : t' ∈ Ioo (0:ℝ) 1 := ⟨hs'.1.trans h3, h4.trans_le ht₀.2⟩
    obtain ⟨l, hl, _, ⟨g1, g2⟩, v, hv, rfl⟩ := H.dens _ _ (lt_strictMono hs' ht' h3)
    have hvI := Ioo_subset_Icc_self hv
    refine ⟨l, hT l hl, χ (Real.sigmoid (φ l v)), ⟨hX.mono hs₀ (sI _) (h1.trans ?_), hX.mono (sI _) ht₀ (lt_trans ?_ h4)⟩, ?_⟩
    · rw [← sig_lt hs']; exact Real.sigmoid_lt g1
    · rw [← sig_lt ht']; exact Real.sigmoid_lt g2
    · rw [H.interval_eq W hP hX hl]
      exact ⟨hX.mono.monotoneOn (sI _) (sI _) (hB.sig_mono hl i0 hvI hv.1).le, hX.mono.monotoneOn (sI _) (sI _) (hB.sig_mono hl hvI i1 hv.2).le⟩

end IGBlueprint.Lib.N48_4Fin
