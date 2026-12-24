import IGBlueprint.Lib.N11_4ScwTop
import IGBlueprint.Lib.N11_4RdrKer

/-! # Node 11.4, the middle of a walk, `CapWish`: the assembly

`capWishN_of`: `CapWishN` from the six steps on one gate (`N11_4ScwDef`) and the four parts which know the walk (`N11_4ScwPar`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_3Fin (sameReading_symm sameReading_trans)
open IGBlueprint.Lib.N11_4Rgd (ChordFam)
open IGBlueprint.Lib.N11_4F (bounded_mono)
open Strand (Based)

variable {A : Scheme}

/-! ### The key of a Borel family -/

/-- The key as a function of the curves. -/
def keyC (Φ : Strand A) (c : (Curve × Curve) × ((Curve × Curve) × Curve)) : Key × Key :=
  ((fun t => Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (flk Φ c.1.1 c.1.2 t), c.2.1.1), (fun t => Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ c.1.1 c.1.2 t), default))

theorem meas_keyC (Φ : Strand A) : Measurable (keyC Φ) := by
  have f : ∀ t, Measurable fun c : (Curve × Curve) × ((Curve × Curve) × Curve) => flk Φ c.1.1 c.1.2 t := fun t => by
    unfold flk
    split_ifs
    · exact measurable_const
    · exact measurable_fst.snd
    · exact measurable_fst.fst
  exact ((measurable_pi_iff.2 fun t => (N11_4Rdr.meas_nearArc _ _).comp (f t)).prodMk measurable_snd.fst.fst).prodMk
    ((measurable_pi_iff.2 fun t => (N11_4Rdr.meas_nearArc _ _).comp (f t)).prodMk measurable_const)

/-! ### Borel families -/

theorem BorelPt.fam {Z : Type} [MeasurableSpace Z] {V : Set Z} {S : Z → Pt} (h : BorelPt V S) (hV : Ana V) (hg : ∀ q ∈ V, (S q).d.good) :
    ChordFam V fun q => (S q).d := ⟨hV, hg, h.word, h.chart⟩

theorem Fam.alt {Z : Type} [MeasurableSpace Z] {V : Set Z} {C : Z → Comparison 1} (h : Fam V C) (hV : Ana V) (hg : ∀ q ∈ V, (C q).alt.d.good) :
    ChordFam V fun q => (C q).alt.d := by
  obtain ⟨w, mw, ew⟩ := h.words
  obtain ⟨f, mf, ef⟩ := h.charts
  exact ⟨hV, hg, ⟨w true, mw true, fun q hq => ew q hq true⟩, ⟨f true, mf true, fun q hq => ef q hq true⟩⟩

theorem chordFam_congr {Z : Type} [MeasurableSpace Z] {V : Set Z} {g g' : Z → ChordData} (h : ChordFam V g) (e : ∀ q ∈ V, g' q = g q) : ChordFam V g' := by
  obtain ⟨a, b, ⟨w, mw, ew⟩, ⟨f, mf, ef⟩⟩ := h
  exact ⟨a, fun q hq => e q hq ▸ b q hq, ⟨w, mw, fun q hq => by rw [e q hq]; exact ew q hq⟩, ⟨f, mf, fun q hq => by rw [e q hq]; exact ef q hq⟩⟩

/-- Two Borel families over the two parts of `V` are one. -/
theorem chordFam_glue {Z : Type} [MeasurableSpace Z] {V M : Set Z} {g : Z → ChordData} (hV : Ana V) (hM : MeasurableSet M) (h : ChordFam (V ∩ M) g)
    (h' : ChordFam (V ∩ Mᶜ) g) : ChordFam V g := by
  obtain ⟨-, b, ⟨w, mw, ew⟩, ⟨f, mf, ef⟩⟩ := h
  obtain ⟨-, b', ⟨w', mw', ew'⟩, ⟨f', mf', ef'⟩⟩ := h'
  refine ⟨hV, fun q hq => ?_, ⟨fun q => if q ∈ M then w q else w' q, mw.ite hM mw', fun q hq => ?_⟩,
    ⟨fun p => if p.1 ∈ M then f p else f' p, mf.ite (measurable_fst hM) mf', fun q hq => ?_⟩⟩
  · by_cases hm : q ∈ M
    · exact b q ⟨hq, hm⟩
    · exact b' q ⟨hq, hm⟩
  · by_cases hm : q ∈ M
    · simp only [hm, ite_true]
      exact ew q ⟨hq, hm⟩
    · simp only [hm, ite_false]
      exact ew' q ⟨hq, hm⟩
  · by_cases hm : q ∈ M
    · simp only [hm, ite_true]
      exact ef q ⟨hq, hm⟩
    · simp only [hm, ite_false]
      exact ef' q ⟨hq, hm⟩

/-- `Fam` only sees the two partitions. -/
theorem Fam.withStop {Z : Type} [MeasurableSpace Z] {V : Set Z} {C : Z → Comparison 1} (h : Fam V C) (S : Z → PrefixStop) (K : Z → Set Curve) :
    Fam V fun q => withStop (C q) (S q) (K q) := ⟨h.words, h.charts, h.common, h.gates⟩

section chain
variable {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H : ℝ} {g : Fin 3 → Key × Key → ℂ → Sph} {E : Fin 3 → Pt → Comparison 1}

theorem Chain.row (c : Chain Φ N₀ B₀ N B δ g E) {z : Pt} (hz : Rdy Φ N₀ B₀ z) : Row3 N B δ z (fun j => g j (key Φ z)) (fun j => E j z) :=
  ⟨c.valid z hz, c.dom z hz, c.next₀ z hz, c.next₁ z hz, c.shut z hz⟩

theorem Gates.cut (hg : Gates Φ N₀ B₀ δ H g) {z : Pt} (hz : Rdy Φ N₀ B₀ z) : Cut3 δ z (fun j => g j (key Φ z)) :=
  ⟨fun j hj => (hg.fit z hz j hj).cuts, hg.apart z hz⟩

/-- **The chain of a Borel family of states is a Borel family.** -/
theorem Chain.fam (hF : FamStep) (hδ : 0 < δ) (hg : Gates Φ N₀ B₀ δ H g) (c : Chain Φ N₀ B₀ N B δ g E) {Z : Type} [MeasurableSpace Z]
    [StandardBorelSpace Z] {V : Set Z} {s : Z → Pt} (hV : Ana V) (hs : BorelPt V s) (hq : ∀ q ∈ V, Rdy Φ N₀ B₀ (s q)) :
    ∀ j, (∀ q ∈ V, Act j (s q)) → Fam V fun q => E j (s q) := by
  obtain ⟨cu, mc, ec⟩ := hs.curves
  let G : Fin 3 → Z × ℂ → Sph := fun j p => g j (keyC Φ (cu p.1)) p.2
  have mG : ∀ j, Measurable (G j) := fun j => (hg.meas j).comp (((meas_keyC Φ).comp (mc.comp measurable_fst)).prodMk measurable_snd)
  have eG : ∀ q ∈ V, ∀ j, (fun p => G j (q, p)) = g j (key Φ (s q)) := fun q hq j => by
    show g j (keyC Φ (cu q)) = _
    rw [← ec q hq]
    rfl
  have one : ∀ j (W : Set Z), W ⊆ V → (∀ q ∈ W, Act j (s q)) → ChordFam W (fun q => (E j (s q)).before.d) → Fam W fun q => E j (s q) := fun j W hW ha hc =>
    hF Z W (fun q => E j (s q)) (G j) (farOf j) N B δ hδ hc (mG j) fun q h => by
      rw [eG q (hW h) j]
      exact ⟨c.valid _ (hq q (hW h)) j (ha q h), c.shut _ (hq q (hW h)) j (ha q h), c.canon _ (hq q (hW h)) j (ha q h)⟩
  have good : ∀ j, ∀ q ∈ V, Act j (s q) → ∀ t, ((E j (s q)).A t).d.good := fun j q hv ha t => ((c.valid _ (hq q hv) j ha).2.2.2.1 t).1
  have base : ChordFam V fun q => (s q).d := BorelPt.fam hs hV fun q hv => (hq q hv).1.good
  -- the states at the box are a Borel part
  let M : Set Z := {q | Boxed Φ.i Φ.a Φ.u ∧ (cu q).2.2 = Curve.const (cu q).2.1.1.finish}
  have hM : MeasurableSet M := by
    refine (MeasurableSet.const _).inter ?_
    exact measurableSet_eq_fun mc.snd.snd (CurveMeas.measurable_const_curve.comp (N1_1.measurable_finish.comp mc.snd.fst.fst))
  have iM : ∀ q ∈ V, (q ∈ M ↔ (s q).μ = .fresh) := fun q hv => by
    have e : q ∈ M ↔ Boxed Φ.i Φ.a Φ.u ∧ (s q).m = Curve.const (s q).u.1.finish := by
      show (_ ∧ _) ↔ _
      rw [← ec q hv]
    rw [e]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hf
      exact hg.moved _ (hq q hv) hf h.1 h.2
    · obtain ⟨h1, h2, -⟩ := (hq q hv).1.fresh h
      exact ⟨h1, h2⟩
  have V0 : Ana (V ∩ M) := hV.inter hM.ana
  have V1 : Ana (V ∩ Mᶜ) := hV.inter hM.compl.ana
  have sub : ∀ {W : Set Z}, W ⊆ V → Ana W → ChordFam W fun q => (s q).d := fun hW aW =>
    ⟨aW, fun q h => base.good q (hW h), base.word.imp fun w h => ⟨h.1, fun q k => h.2 q (hW k)⟩, base.chart.imp fun f h => ⟨h.1, fun q k => h.2 q (hW k)⟩⟩
  have f0 : Fam (V ∩ M) fun q => E 0 (s q) := one 0 _ inter_subset_left (fun q h _ => (iM q h.1).1 h.2)
    (chordFam_congr (sub inter_subset_left V0) fun q h => (c.row (hq q h.1)).dom_fresh ((iM q h.1).1 h.2))
  have c1 : ChordFam V fun q => (E 1 (s q)).before.d := by
    refine chordFam_glue hV hM ?_ ?_
    · refine chordFam_congr (Fam.alt f0 V0 fun q h => good 0 q h.1 (fun _ => (iM q h.1).1 h.2) true) fun q h => ?_
      exact (c.next₀ _ (hq q h.1) ((iM q h.1).1 h.2)).symm
    · exact chordFam_congr (sub inter_subset_left V1) fun q h => (c.row (hq q h.1)).dom_else fun hf => h.2 ((iM q h.1).2 hf)
  have f1 : Fam V fun q => E 1 (s q) := one 1 V Subset.rfl (fun q _ => act_one _) c1
  have f2 : Fam V fun q => E 2 (s q) := one 2 V Subset.rfl (fun q _ => act_two _)
    (chordFam_congr (Fam.alt f1 hV fun q h => good 1 q h (act_one _) true) fun q h => (c.next₁ _ (hq q h)).symm)
  intro j hj
  fin_cases j
  · exact one 0 V Subset.rfl hj (chordFam_congr base fun q h => (c.row (hq q h)).dom_fresh (hj q h rfl))
  · exact f1
  · exact f2

end chain

/-! ### The assembly -/

theorem ok_le {Φ : Strand A} {D D' : ℝ} (hD : D ≤ D') (h : Φ.OK D') : Φ.OK D := ⟨hD.trans h.deep, h.compat, h.clear, h.ne, h.tied₀, h.tied₁⟩

/-- The launch point and the goal are joined before a gate which does not separate them. -/
theorem Cuts.past {δ : ℝ} {z : Pt} {g : ℂ → Sph} (hd : z.d.good) (h : Cuts false δ z.d g) : Past z g := by
  have sub : frontOf z.d.region g ⊆ z.d.region \ g '' transverse := connectedComponentIn_subset _ _
  have key : ∀ u ∈ closure half, u ∈ closure (half ∩ z.d.f ⁻¹' frontOf z.d.region g) → z.d.f u ∈ closure (frontOf z.d.region g) := fun u hu k =>
    ((hd.2.1.2 u hu).mono (inter_subset_left.trans subset_closure)).mem_closure k fun _ hq => hq.2
  have sc : closure (half ∩ z.d.f ⁻¹' frontOf z.d.region g) ⊆ closure half := closure_mono inter_subset_left
  exact ⟨_, isPreconnected_connectedComponentIn, sub.trans sdiff_subset, disjoint_left.2 fun p hp => (sub hp).2,
    key _ (sc h.front) h.front, key _ (sc (h.side.2 rfl)) (h.side.2 rfl)⟩

theorem Fit.seat {Φ : Strand A} {δ H : ℝ} {z : Pt} {j : Fin 3} {g g' : ℂ → Sph} (hd : z.d.good) (h : Fit Φ δ H z j g) (e : EqOn g' g withRails) : Seat Φ H z j g' := by
  have e1 : g' '' rect = g '' rect := image_congr fun q hq => e ⟨hq.1, hq.2.1.le, hq.2.2.le⟩
  have e2 : g' '' withRails = g '' withRails := image_congr fun q hq => e hq
  refine ⟨(h.cuts.cont.mono withRails_sub_long).congr e, ?_, fun p hp => e hp ▸ h.near p (withRails_sub_long hp), ?_, fun σ hσ => ?_, fun hj => ?_⟩
  · rw [e1]
    rintro _ ⟨p, hp, rfl⟩
    exact h.cuts.inside p (rect_sub_long hp) hp.2
  · rcases h.rails with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨fun p hp h0 => e hp ▸ a p (withRails_sub_long hp) h0, fun p hp h0 => e hp ▸ b p (withRails_sub_long hp) h0⟩
    · exact Or.inr ⟨fun p hp h0 => e hp ▸ a p (withRails_sub_long hp) h0, fun p hp h0 => e hp ▸ b p (withRails_sub_long hp) h0⟩
  · rw [e2]
    exact (h.off σ (Or.inl hσ)).mono_right (image_mono withRails_sub_long)
  · subst hj
    obtain ⟨K, h1, h2, h3, h4⟩ := Cuts.past hd h.cuts
    refine ⟨K, h1, h2, ?_, h4⟩
    rwa [show g' '' transverse = g '' transverse from image_congr fun q hq => e hq.1]

/-! ### The gates against the bands -/

theorem long_rect : long ⊆ closure rect := fun p hp => by
  have c : Tendsto (fun t : ℝ => p + t • (rCenter - p)) (𝓝[>] 0) (𝓝 p) := by
    have k : Continuous fun t : ℝ => p + t • (rCenter - p) := by fun_prop
    have e := k.tendsto 0
    simp only [zero_smul, add_zero] at e
    exact e.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto c ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  obtain ⟨h1, h2⟩ := abs_le.1 hp.1
  obtain ⟨h3, h4⟩ := abs_lt.1 rCenter_rect.1
  obtain ⟨h5, h6⟩ := rCenter_rect.2
  obtain ⟨h7, h8⟩ := hp.2
  have s : 0 < 1 - t := sub_pos.2 ht.2
  have er : (p + t • (rCenter - p)).re = (1 - t) * p.re + t * rCenter.re := by simp; ring
  have ei : (p + t • (rCenter - p)).im = (1 - t) * p.im + t * rCenter.im := by simp; ring
  refine ⟨?_, ?_⟩
  · rw [er, abs_lt]
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩
  · rw [ei]
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩

/-- A gate keeps off the two ends of the half plane. -/
theorem Fit.tips {Φ : Strand A} {δ H : ℝ} {z : Pt} {j : Fin 3} {g : ℂ → Sph} (hd : z.d.good) (h : Fit Φ δ H z j g) {p : ℂ} (hp : p ∈ long) :
    g p ≠ pt 0 ∧ g p ≠ pole := by
  have k : MapsTo g rect (band ((gEnd Φ j).sign * Φ.h (gEnd Φ j)) H) := fun q hq => by
    obtain ⟨w, hw, e⟩ := hd.2.2 (h.cuts.inside q (rect_sub_long hq) hq.2)
    have n := abs_le.1 (h.near q (rect_sub_long hq))
    have w0 : w ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) hw
    refine ⟨?_, ?_⟩
    · rintro (c | c)
      · rw [← e] at c; exact OnePoint.coe_ne_infty _ c
      · linarith [c.2]
    · rintro (c | c)
      · rw [← e] at c; exact w0 (OnePoint.coe_injective c)
      · linarith [c.2]
  have c := ((h.cuts.cont p hp).mono rect_sub_long).mem_closure (long_rect hp) k
  rw [(N10_9Fin.isClosed_band _ _).closure_eq] at c
  exact ⟨fun e => c.2 (Or.inl e), fun e => c.1 (Or.inl e)⟩

theorem two_ends (Φ : Strand A) (i j : Fin 3) : gEnd Φ i = gEnd Φ j ∨
    |(gEnd Φ i).sign * Φ.h (gEnd Φ i) - (gEnd Φ j).sign * Φ.h (gEnd Φ j)| = |Φ.h Φ.a + Φ.h Φ.b| := by
  have key : |Φ.a.sign * Φ.h Φ.a - Φ.b.sign * Φ.h Φ.b| = |Φ.h Φ.a + Φ.h Φ.b| := by
    unfold Strand.a Strand.b endA endB
    cases Φ.i
    · simp [End.sign]
    · rw [← abs_neg]; simp [End.sign]; ring_nf
  unfold gEnd
  split_ifs
  · exact Or.inl rfl
  · rw [abs_sub_comm]; exact Or.inr key
  · exact Or.inr key
  · exact Or.inl rfl

/-- **The band round a gate contains each gate, or misses it.** -/
theorem Fit.whole {Φ : Strand A} {δ H : ℝ} {z : Pt} {i j : Fin 3} {g g' : ℂ → Sph} (hd : z.d.good) (h : Fit Φ δ H z j g) (h' : Fit Φ δ H z i g') {r : ℝ}
    (hr : Rad Φ H r) : N11_4Sqc.Whole g' (g rCenter) r := by
  have hc := abs_le.1 (h.near rCenter (rect_sub_long rCenter_rect))
  have hin : (∀ p ∈ long, |level (g' p) - level (g rCenter)| < r) → N11_4Sqc.Whole g' (g rCenter) r := fun k => by
    refine Or.inl ?_
    have hO : IsOpen ({z | low (level (g rCenter) + r) z} ∩ {z | high (level (g rCenter) - r) z}) := (N14_1.isOpen_low _).inter (N14_1.isOpen_high _)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨t0, t1⟩ := h'.tips hd hp
    have n := abs_lt.1 (k p hp)
    refine mem_interior.2 ⟨_, ?_, hO, Or.inr ⟨t1, by linarith⟩, Or.inr ⟨t0, by linarith⟩⟩
    rintro z ⟨h2, h3⟩
    refine ⟨?_, ?_⟩
    · rintro (c | c)
      · rcases h2 with e | e
        · exact OnePoint.coe_ne_infty _ (e.symm.trans c)
        · exact e.1 c
      · rcases h2 with e | e
        · exact c.1 e
        · linarith [c.2, e.2]
    · rintro (c | c)
      · rcases h3 with e | e
        · exact OnePoint.coe_ne_infty _ (c.symm.trans e)
        · exact e.1 c
      · rcases h3 with e | e
        · exact c.1 e
        · linarith [c.2, e.2]
  rcases two_ends Φ i j with e | e
  · refine hin fun p hp => ?_
    have n := abs_le.1 (h'.near p hp)
    rw [e] at n
    exact abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.1]⟩
  · rcases hr.2 with h2 | h2
    · refine Or.inr (disjoint_left.2 ?_)
      rintro _ ⟨p, hp, rfl⟩ ⟨b1, b2⟩
      obtain ⟨t0, t1⟩ := h'.tips hd hp
      have n := abs_le.1 (h'.near p hp)
      have m1 : level (g' p) ≤ level (g rCenter) + r := not_lt.1 fun c => b1 (Or.inr ⟨t0, c⟩)
      have m2 : level (g rCenter) - r ≤ level (g' p) := not_lt.1 fun c => b2 (Or.inr ⟨t1, c⟩)
      have l := le_abs_self (Φ.h Φ.a + Φ.h Φ.b)
      rw [← e] at l
      have u : |(gEnd Φ i).sign * Φ.h (gEnd Φ i) - (gEnd Φ j).sign * Φ.h (gEnd Φ j)| ≤ r + 2 * H := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · refine hin fun p hp => ?_
      have n := abs_le.1 (h'.near p hp)
      have u := abs_le.1 e.le
      exact abs_lt.2 ⟨by linarith, by linarith⟩
theorem run_of {Φ : Strand A} {z : Pt} {σ : Curve} (h : StrokeOr Φ z σ) : Run z.d σ := h.elim (fun h => Or.inr ⟨h.simple, h.start, h.stage⟩) Or.inl

/-- **`CapWish` for the corrected states.** -/
theorem capWishN_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k)
    (s₁ : ShutStep) (s₂ : NextStep) (s₃ : RunStep) (s₄ : N11_4Sqh.LocStepF) (s₅ : N11_4Sqh.SealStepF) (s₆ : FamStep)
    (w₁ : GateStep Adm i k p) (w₂ : ReadStep Adm i k p) (w₃ : LawStep Adm i k p) (w₄ : RecStep Adm i k p) : CapWishN Adm i k p := by
  filter_upwards [w₁, w₂, w₃, w₄] with L u₁ u₂ u₃ u₄ A hA J₀ J₁ b₀ b₁ s N₀ B₀
  obtain ⟨δ, H, E₁, hδ, gates⟩ := u₁ A hA J₀ J₁ b₀ b₁ s N₀ B₀
  obtain ⟨N, B, hB, row⟩ := exists_row s₁ s₂ N₀ (lt_max_of_lt_right (zero_lt_one' ℝ) : 0 < max B₀ 1) hδ
  obtain ⟨E₂, reads⟩ := u₂ A hA J₀ J₁ b₀ b₁ s N₀ B₀ N B δ H hB hδ
  obtain ⟨E₃, laws⟩ := u₃ A hA J₀ J₁ b₀ b₁ s N₀ B₀ N B δ H hB hδ
  obtain ⟨E₄, recs⟩ := u₄ A hA J₀ J₁ b₀ b₁ s N₀ B₀ N B δ H hB hδ
  refine ⟨N, B, δ, H, max (max E₁ E₂) (max E₃ E₄), hB, hδ, fun C D D₀ D₁ => ?_⟩
  intro Φ ok
  obtain ⟨g, hg⟩ := gates C D D₀ D₁ (ok_le ((le_max_left _ _).trans (le_max_left _ _)) ok)
  have rd := reads C D D₀ D₁ (ok_le ((le_max_right _ _).trans (le_max_left _ _)) ok) g hg
  -- the chain
  have ex : ∀ z, ∃ E, Rdy Φ N₀ B₀ z → Row3 N B δ z (fun j => g j (key Φ z)) E ∧ ∀ j, Act j z → Canon (farOf j) (g j (key Φ z)) (E j) := fun z => by
    by_cases hz : Rdy Φ N₀ B₀ z
    · obtain ⟨E, h⟩ := row z _ hz.1.good (bounded_mono hz.1.bounded le_rfl (le_max_left _ _)) (hg.cut hz)
      exact ⟨E, fun _ => h⟩
    · exact ⟨fun _ => ⟨fun _ => ⟨default, default, fun _ => default⟩, ⟨∅, id⟩, ∅⟩, fun h => absurd h hz⟩
  choose F hF using ex
  let E : Fin 3 → Pt → Comparison 1 := fun j z => F z j
  have ch : Chain Φ N₀ B₀ N B δ g E := ⟨fun z hz => (hF z hz).1.valid, fun z hz => (hF z hz).1.dom, fun z hz => (hF z hz).1.next₀,
    fun z hz => (hF z hz).1.next₁, fun z hz => (hF z hz).1.shut, fun z hz => (hF z hz).2⟩
  obtain ⟨S, K, l1, l2, l3⟩ := laws C D D₀ D₁ (ok_le ((le_max_left _ _).trans (le_max_right _ _)) ok) g E hg ch
  obtain ⟨Rf, fR, l4⟩ := recs C D D₀ D₁ (ok_le ((le_max_right _ _).trans (le_max_right _ _)) ok) g E hg ch
  let T : Fin 4 → Pt → Measure Curve := ![fun z => lawIn Φ z.d z, fun z => lawIn Φ (E 1 z).before.d z, fun z => lawIn Φ (E 2 z).before.d z,
    fun z => lawIn Φ (E 2 z).alt.d z]
  -- the places
  have pl : ∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z → EqOn ((E j z).before.place 0) (g j (key Φ z)) withRails := fun z hz j hj => (ch.shut z hz j hj).place false
  -- the readings on the rails
  have sr : ∀ z z', Rdy Φ N₀ B₀ z → Rdy Φ N₀ B₀ z' → key Φ z = key Φ z' → ∀ j, Act j z → Act j z' → SameRails (E j z) (E j z') := by
    intro z z' hz hz' hq j hj hj' q h
    have r := ch.row hz
    have r' := ch.row hz'
    obtain ⟨G, hG⟩ := exists_lift s₁ (lt_max_of_lt_right (zero_lt_one' ℝ) : 0 < max B₀ 1) hδ hz.1.good
      (bounded_mono hz.1.bounded le_rfl (le_max_left _ _)) ((hg.cut hz).cuts j hj)
    obtain ⟨G', hG'⟩ := exists_lift s₁ (lt_max_of_lt_right (zero_lt_one' ℝ) : 0 < max B₀ 1) hδ hz'.1.good
      (bounded_mono hz'.1.bounded le_rfl (le_max_left _ _)) ((hg.cut hz').cuts j hj')
    have a := r.reads hB hδ s₁ s₂ hz.1.good (hg.cut hz) hj hG q h
    have a' := r'.reads hB hδ s₁ s₂ hz'.1.good (hg.cut hz') hj' hG' q h
    have b := rd z z' hz hz' hq j hj hj' G G' hG (by rw [hq]; exact hG') q h
    exact sameReading_trans (sameReading_symm a) (sameReading_trans b a')
  refine ⟨fun j z => withStop (E j z) (S j z) (K j z), T, Rf, fR, ⟨fun z hz j hj => ?_, fun z hz => ?_, ch.next₀, ch.next₁, fun z hz hi => ?_, ?_,
    fun z hz j hj => (hg.fit z hz j hj).seat hz.1.good (pl z hz j hj), ?_, fun z z' hz hz' hq j hj hj' => sr z z' hz hz' hq j hj hj', ?_⟩⟩
  · obtain ⟨-, -, v⟩ := ch.valid z hz j hj
    exact ⟨(l1 z hz j hj).1, (l1 z hz j hj).2, v⟩
  · have := ch.dom z hz
    by_cases hf : z.μ = .fresh
    · rw [ite_eq_left hf] at this ⊢
      exact this
    · rw [ite_eq_right hf] at this ⊢
      exact this
  · refine ⟨rfl, fun hf => ?_, l4 z hz hi, fun j hj => ⟨?_, ?_⟩⟩
    · show lawIn Φ (E 1 z).before.d z = lawIn Φ z.d z
      rw [(ch.row hz).dom_else hf]
    · refine Eq.trans ?_ (l2 z hz hi j hj false).symm
      fin_cases j
      · show lawIn Φ z.d z = lawIn Φ (E 0 z).before.d z
        rw [(ch.row hz).dom_fresh (hj rfl)]
      · rfl
      · rfl
    · refine Eq.trans ?_ (l2 z hz hi j hj true).symm
      fin_cases j
      · show lawIn Φ (E 1 z).before.d z = lawIn Φ (E 0 z).alt.d z
        rw [ch.next₀ z hz (hj rfl)]
      · show lawIn Φ (E 2 z).before.d z = lawIn Φ (E 1 z).alt.d z
        rw [ch.next₁ z hz]
      · rfl
  · intro Z _ _ V s hV hs hq j hj
    have fa := ch.fam s₆ hδ hg hV hs (fun q hv => (hq q hv).1) j hj
    exact ⟨Fam.withStop fa _ _, l3 Z V s hV hs hq j hj fa⟩
  · intro z z' hz hz' hq j hj hj' q h
    refine (pl z hz j hj h).trans (Eq.trans ?_ (pl z' hz' j hj' h).symm)
    rw [hq]
  · intro z z' hz hz' hq j hj hj' σ σ' hσ hσ' f1 f2 r hr hR tw
    have e : (E j z).before.place 0 rCenter = g j (key Φ z) rCenter := pl z hz j hj ⟨rCenter_rect.1, rCenter_rect.2.1.le, rCenter_rect.2.2.le⟩
    have tw' : Twn Φ.k (g j (key Φ z) rCenter) r z.d σ z'.d σ' := e ▸ tw
    have r' : Row3 N B δ z' (fun j => g j (key Φ z)) (fun j => E j z') := by rw [hq]; exact ch.row hz'
    have c' : Cut3 δ z' (fun j => g j (key Φ z)) := by rw [hq]; exact hg.cut hz'
    have o' : ∀ j, Act j z' → Disjoint σ'.trace (g j (key Φ z) '' long) := by rw [hq]; exact fun j hj => (hg.fit z' hz' j hj).off σ' hσ'
    have box : ∀ w, Rdy Φ N₀ B₀ w → w.μ = .fresh → Boxed Φ.i Φ.a Φ.u := fun w hw h => (hw.1.fresh h).1
    show ∀ t, Twn Φ.k ((E j z).before.place 0 rCenter) r ((E j z).A t).d σ ((E j z').A t).d σ'
    rw [e]
    exact (ch.row hz).twins r' hδ s₂ s₃ s₄ s₅ hk hz.1.good hz'.1.good (hg.cut hz) c' (fun j => sr z z' hz hz' hq j)
      (fun j hj => (ch.canon z hz j hj).word) (fun j hj => (ch.canon z' hz' j hj).word)
      (fun h h' => by rw [hq]; exact hg.sealed z' hz' h' (box z hz h)) (fun h h' => hg.sealed z hz h' (box z' hz' h))
      (run_of hσ) (run_of hσ') f1 f2 (fun j hj => (hg.fit z hz j hj).off σ hσ) o' hj hj' hr
      (fun i hi => (hg.fit z hz j hj).whole hz.1.good (hg.fit z hz i hi) hR) tw'

end IGBlueprint.Lib.N11_4Scw
