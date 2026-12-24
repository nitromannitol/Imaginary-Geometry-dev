import IGBlueprint.Lib.PrintedP5Local
import IGBlueprint.Lib.PrintedP5LocalRecord

/-!
# Theorem 1.7 of Imaginary Geometry IV: records which are seen in a window

A record `Z` of the field comes with a set `K (Z f)` in the domain. It is a `SeenRecord` if two good fields which agree
on a window have the same record as soon as the set of one of them lies in this window. Then:

* the record is local and the field splits given the record, with everything `LocalRecord` asks for
  (`SeenRecord.exists_mean`);
* two such records together are again such a record, and its set is the union (`SeenRecord.prod`);
* the line of the field at a positive stopping time which it reaches is such a record (`seenRecord_line`).

`offStopped_local_germ` is `offStopped_local` with all of `LocalRecord` for its mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

/-! ### Windows -/

theorem win_union {U : Window} (S S' : Set ℂ) :
    win (points U \ (S ∪ S')) = win (points U \ S) ⊓ win (points U \ S') := by
  apply TopologicalSpace.Opens.ext
  show interior (points U \ (S ∪ S')) = interior (points U \ S) ∩ interior (points U \ S')
  rw [← interior_inter]
  congr 1
  ext z
  exact ⟨fun h => ⟨⟨h.1, fun h' => h.2 (Or.inl h')⟩, ⟨h.1, fun h' => h.2 (Or.inr h')⟩⟩,
    fun h => ⟨h.1.1, fun h' => h'.elim h.1.2 h.2.2⟩⟩

/-! ### Records which are seen in a window -/

/-- The record `Z` with the set `K (Z f)`. For fields in `G` the set is relatively closed in the domain, it is not
empty, and it leaves an allowed window; and fields which agree on a window have the same record if the set of one of
them lies in this window. -/
structure SeenRecord (b : Background) {Y : Type} [MeasurableSpace Y] (Z : Fld b.U → Y) (K : Y → Set ℂ)
    (G : Set (Fld b.U)) : Prop where
  meas : AEMeasurable Z b.law
  window : Measurable fun y => win (points b.U \ K y)
  away : ∀ W : Window, MeasurableSet {y | Disjoint (K y) (points b.U \ points W)}
  ae : ∀ᵐ f ∂b.law, f ∈ G
  wall : ∀ f ∈ G, b.wall (win (points b.U \ K (Z f))) = K (Z f)
  nonempty : ∀ f ∈ G, (K (Z f)).Nonempty
  allowed : ∀ f ∈ G, b.allowed (win (points b.U \ K (Z f)))
  read : ∀ W ≤ b.U, ∀ f ∈ G, ∀ f' ∈ G, b.gauge.localize W f = b.gauge.localize W f' →
    Disjoint (K (Z f)) (points b.U \ points W) → Z f' = Z f

/-- The record, if its set lies in the window `W`. -/
def seenIn {Y : Type} (U W : Window) (K : Y → Set ℂ) (y : Y) : Option Y :=
  if Disjoint (K y) (points U \ points W) then some y else none

namespace SeenRecord

variable {b : Background} {Y : Type} [MeasurableSpace Y] {Z : Fld b.U → Y} {K : Y → Set ℂ} {G : Set (Fld b.U)}
  {W : Window}

theorem sub (R : SeenRecord b Z K G) {f : Fld b.U} (hf : f ∈ G) : K (Z f) ⊆ points b.U := by
  rw [← R.wall f hf]
  exact sdiff_subset

theorem measurable_seenIn (R : SeenRecord b Z K G) (W : Window) : Measurable (seenIn b.U W K) :=
  Measurable.ite (R.away W) N25_1.measurable_option_some measurable_const

theorem seenIn_eq (R : SeenRecord b Z K G) (hW : W ≤ b.U) {f f' : Fld b.U} (hf : f ∈ G) (hf' : f' ∈ G)
    (e : b.gauge.localize W f = b.gauge.localize W f') : seenIn b.U W K (Z f) = seenIn b.U W K (Z f') := by
  by_cases hd : Disjoint (K (Z f)) (points b.U \ points W)
  · rw [R.read W hW f hf f' hf' e hd]
  · by_cases hd' : Disjoint (K (Z f')) (points b.U \ points W)
    · rw [R.read W hW f' hf' f hf e.symm hd']
    · unfold seenIn
      rw [ite_eq_right hd, ite_eq_right hd']

/-- What a window sees of the record is read from the field on the window. -/
theorem condExp_seenIn [IsProbabilityMeasure b.law] (hb : b.valid) (R : SeenRecord b Z K G) (hW : W ≤ b.U)
    {S : Set (Option Y)} (hS : MeasurableSet S) :
    let Q := {f | seenIn b.U W K (Z f) ∈ S}
    condExp (readSigma b.law id) b.law (Q.indicator fun _ => (1 : ℝ)) =ᵐ[b.law] Q.indicator (fun _ => (1 : ℝ)) ∧
    condExp (readSigma b.law (b.gauge.localize W ∘ id)) b.law (Q.indicator fun _ => (1 : ℝ)) =ᵐ[b.law]
      Q.indicator (fun _ => (1 : ℝ)) := by
  intro Q
  have hQ : NullMeasurableSet Q b.law := ((R.measurable_seenIn W).comp_aemeasurable R.meas).nullMeasurable hS
  have := LQGMetric.standardBorelSpace_distOn b.U
  have := LQGMetric.standardBorelSpace_distOn W
  constructor
  · refine condExp_read hQ (read_of_fibres measurable_id R.ae hQ fun x _ y _ e => ?_)
    rw [show x = y from e]
  · refine condExp_read hQ (read_of_fibres ((N25_3Fin.measurable_localize hb hW).comp measurable_id) R.ae hQ
      fun x hx y hy e => ?_)
    show seenIn b.U W K (Z x) ∈ S ↔ seenIn b.U W K (Z y) ∈ S
    rw [R.seenIn_eq hW hx hy e]

/-- **The record is local on every window.** -/
theorem localOn [IsProbabilityMeasure b.law] (hb : b.valid) (R : SeenRecord b Z K G) (hW : W ≤ b.U)
    {h0 : Fld b.U → Fld b.U} (h0m : Measurable h0) (h0e : id =ᵐ[b.law] h0) :
    N25_1.LocalOn b b.law h0 Z (fun f => win (points b.U \ K (Z f))) W := by
  set L : Fld b.U → Fld W := b.gauge.localize W with hL
  have hLm : Measurable L := N25_3Fin.measurable_localize hb hW
  set κ := condDistrib h0 (L ∘ h0) b.law with hκe
  have hκ : Given b.law (L ∘ h0) h0 κ :=
    N21_2.given_condDistrib (hLm.comp h0m).aemeasurable h0m.aemeasurable
  have hDm : Measurable fun f => seenIn b.U W K (R.meas.mk _ f) := (R.measurable_seenIn W).comp R.meas.measurable_mk
  refine ⟨κ, inferInstance, hκ, fun f g hf hg => ?_⟩
  intro Z_W
  have e : ∀ᵐ x ∂b.law, Z_W x = seenIn b.U W K (R.meas.mk _ x) := by
    filter_upwards [R.ae, R.meas.ae_eq_mk] with x hx hx'
    rw [← hx']
    show (if b.wall (win (points b.U \ K (Z x))) ⊆ points W then some (Z x) else none) = seenIn b.U W K (Z x)
    rw [R.wall x hx]
    unfold seenIn
    refine if_congr ⟨fun h => Set.disjoint_left.2 fun z hz hz' => hz'.2 (h hz), fun h z hz => ?_⟩ rfl rfl
    exact by_contra fun hz' => Set.disjoint_left.1 h hz ⟨R.sub hx hz, hz'⟩
  have h1 := N25_3.SwapRecord h0m hLm hκ hDm (fun S hS => by
    obtain ⟨h2, h3⟩ := R.condExp_seenIn hb hW hS
    have e1 : readSigma b.law id = readSigma b.law h0 := N21_1Pair.disk_readSigma_congr h0e
    have e2 : readSigma b.law (L ∘ id) = readSigma b.law (L ∘ h0) :=
      N21_1Pair.disk_readSigma_congr (h0e.mono fun x hx => congrArg L hx)
    rw [e1] at h2
    rw [e2] at h3
    have e3 : (((fun f => seenIn b.U W K (R.meas.mk _ f)) ⁻¹' S).indicator (1 : Fld b.U → ℝ)) =ᵐ[b.law]
        {f | seenIn b.U W K (Z f) ∈ S}.indicator fun _ => (1 : ℝ) := by
      refine indicator_ae_eq_of_ae_eq_set ?_
      filter_upwards [R.meas.ae_eq_mk] with x hx
      refine propext ?_
      show seenIn b.U W K (R.meas.mk _ x) ∈ S ↔ seenIn b.U W K (Z x) ∈ S
      rw [← hx]
    exact ((condExp_congr_ae e3).trans h2).trans ((condExp_congr_ae e3).trans h3).symm) f g hf hg
  calc (∫⁻ x, f (Z_W x) * g (h0 x) ∂b.law)
      = ∫⁻ x, f (seenIn b.U W K (R.meas.mk _ x)) * g (h0 x) ∂b.law :=
        lintegral_congr_ae (e.mono fun x hx => by simp only [hx])
    _ = ∫⁻ x, f (seenIn b.U W K (R.meas.mk _ x)) * (∫⁻ t, g t ∂κ (L (h0 x))) ∂b.law := h1
    _ = _ := lintegral_congr_ae (e.mono fun x hx => by simp only [hx]; rfl)

/-- **The field splits given the record**, with the germ of the field at the set and with the mean, for one mean. -/
theorem exists_mean [IsProbabilityMeasure b.law] (hb : b.valid) (hpl : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r)
    (R : SeenRecord b Z K G) :
    ∃ M : Fld b.U → Fld b.U, LocalRecord b Z (fun f => win (points b.U \ K (Z f))) M := by
  have hr : Recovers b.law Z fun f => win (points b.U \ K (Z f)) :=
    ⟨R.meas, _, R.window, ae_of_all _ fun _ => rfl⟩
  obtain ⟨M, h1, h2⟩ := N25_1.germMean_of_local hb hpl (P := b.law) (h := id)
    ⟨aemeasurable_id, Measure.map_id⟩ R.meas hr (fun f z hz => (interior_subset hz).1)
    (R.ae.mono fun f hf => N25_3Fin.adm_allowed hb (R.allowed f hf))
    (R.ae.mono fun f hf => by
      show (b.wall (win (points b.U \ K (Z f)))).Nonempty
      rw [R.wall f hf]
      exact R.nonempty f hf)
    fun W hW _ => R.localOn hb hW (aemeasurable_id.measurable_mk) aemeasurable_id.ae_eq_mk
  exact ⟨M, hr, fun h0 h0m h0e W hW _ => R.localOn hb hW h0m h0e, h1, h2⟩

/-- **Two records together**, with the union of the two sets. -/
theorem prod {Y' : Type} [MeasurableSpace Y'] {Z' : Fld b.U → Y'} {K' : Y' → Set ℂ} {G' : Set (Fld b.U)}
    (R : SeenRecord b Z K G) (R' : SeenRecord b Z' K' G') :
    SeenRecord b (fun f => (Z f, Z' f)) (fun y => K y.1 ∪ K' y.2) (G ∩ G') where
  meas := R.meas.prodMk R'.meas
  window := by
    have h : (fun y : Y × Y' => win (points b.U \ (K y.1 ∪ K' y.2))) =
        fun y => win (points b.U \ K y.1) ⊓ win (points b.U \ K' y.2) := funext fun y => win_union _ _
    show Measurable fun y : Y × Y' => win (points b.U \ (K y.1 ∪ K' y.2))
    rw [h]
    exact N30_2Fin.measurable_inf_window.comp
      ((R.window.comp measurable_fst).prodMk (R'.window.comp measurable_snd))
  away W := by
    have h : {y : Y × Y' | Disjoint (K y.1 ∪ K' y.2) (points b.U \ points W)} =
        Prod.fst ⁻¹' {y | Disjoint (K y) (points b.U \ points W)} ∩
          Prod.snd ⁻¹' {y | Disjoint (K' y) (points b.U \ points W)} := by
      ext y
      exact disjoint_union_left
    show MeasurableSet {y : Y × Y' | Disjoint (K y.1 ∪ K' y.2) (points b.U \ points W)}
    rw [h]
    exact (measurable_fst (R.away W)).inter (measurable_snd (R'.away W))
  ae := R.ae.and R'.ae
  wall f hf := by
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (R.wall f hf.1) (R'.wall f hf.2))
    show b.wall (win (points b.U \ (K (Z f) ∪ K' (Z' f)))) =
      b.wall (win (points b.U \ K (Z f))) ∪ b.wall (win (points b.U \ K' (Z' f)))
    rw [win_union]
    show points b.U \ (points (win (points b.U \ K (Z f))) ∩ points (win (points b.U \ K' (Z' f)))) =
      points b.U \ points (win (points b.U \ K (Z f))) ∪ points b.U \ points (win (points b.U \ K' (Z' f)))
    exact sdiff_inter
  nonempty f hf := (R.nonempty f hf.1).inl
  allowed f hf := by
    refine ⟨fun z hz => (interior_subset hz).1, fun hU => N26_1Fin.adm_mono ((R.allowed f hf.1).2 hU) ?_⟩
    show win (points b.U \ (K (Z f) ∪ K' (Z' f))) ≤ win (points b.U \ K (Z f))
    rw [win_union]
    exact inf_le_left
  read W hW f hf f' hf' e hd := by
    obtain ⟨h₁, h₂⟩ := disjoint_union_left.1 hd
    exact Prod.ext (R.read W hW f hf.1 f' hf'.1 e h₁) (R'.read W hW f hf.2 f' hf'.2 e h₂)

end SeenRecord

/-! ### The line at a stopping time -/

section Line

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N46_2Fin

/-- **The line of the field at a stopping time is a record which is seen in a window.** -/
theorem seenRecord_line {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    {u : ℂ} {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {T : Fld b.U → ℝ} (hT : RecordStop b.law (fun f => offPast (F f)) T)
    (hpos : ∀ᵐ f ∂b.law, 0 < T f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = T f) :
    ∃ G : Set (Fld b.U), SeenRecord b (fun f => offStopped (F f) (T f)) offSet G ∧
      ∀ f ∈ G, IsCompact (offSet (offStopped (F f) (T f))) := by
  have hq : flowing p.q := ⟨hp.1, hk⟩
  have hbg : Bgd b p := hb.imp And.left id
  have := hbg.isProb hp hq
  obtain ⟨hG, ⟨Φ, hΦ⟩, -⟩ := graph28_3 frozen27_5 N28_2Proof.n28_2 hq
  have hv : v / (sd p.q).σ * (sd p.q).σ = v := div_mul_cancel₀ _ (N28_2Fin.σ_ne (good hq) hq.2)
  have hr : ∀ s : ℚ, ∃ C : Set (ℚ → Option Curve), ∀ᵐ f ∂b.law, T f ≤ s ↔ offPast (F f) s ∈ C := by
    intro s
    obtain ⟨B, ⟨C, -, rfl⟩, h⟩ := hT.2 (s : ℝ)
    exact ⟨C, h⟩
  choose C hC using hr
  have hn : ∀ᵐ f ∂b.law, Nice hq hG Φ (v / (sd p.q).σ) v u C f (F f) (T f) := by
    filter_upwards [hF.2, hbg.lift hp hq (ae_gst hq hG hΦ (v / (sd p.q).σ) (Complex.exp u)),
      ae_all_iff.2 hC, hpos] with f h1 h2 h3 h4
    exact ⟨h1.1, fun L hL => (h2 L hL).imp fun g hg => ⟨hg.1.1, hg.2⟩, h3, h4.1, h4.2⟩
  have hN : ∀ f ∈ {f | Nice hq hG Φ (v / (sd p.q).σ) v u C f (F f) (T f)},
      Nice hq hG Φ (v / (sd p.q).σ) v u C f (F f) (T f) := fun f hf => hf
  exact ⟨{f | Nice hq hG Φ (v / (sd p.q).σ) v u C f (F f) (T f)}, {
    meas := aemeasurable_stopped hF.1 hT.1 (hn.mono fun f hf => ⟨arcy_of_cont hf.cont, hf.reach⟩)
    window := measurable_awayWin b.U
    away := fun W => measurableSet_away b.U.isOpen W.isOpen
    ae := hn
    wall := fun f hf => (hN f hf).wall
    nonempty := fun f hf => (hN f hf).nonempty
    allowed := fun f hf => (hN f hf).allowed
    read := fun W hW f hf f' hf' e hd =>
      Nice.stopped_eq hv hW (hN f hf) (hN f' hf') (alike_of_localize hb hq e) hd }, fun f hf => (hN f hf).compact⟩

end Line

set_option linter.unusedVariables false in
/-- **The line at a stopping time is a local set, and its mean has all the properties of `LocalRecord`.** The first
three conclusions are those of `offStopped_local`; its last one is the field `mean` of `LocalRecord`. -/
theorem offStopped_local_germ {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) {v : ℝ}
    {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {T : Fld b.U → ℝ} (hT : RecordStop b.law (fun f => offPast (F f)) T)
    (hpos : ∀ᵐ f ∂b.law, 0 < T f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = T f) :
    let H := fun f => offStopped (F f) (T f)
    let A := fun f => win (points b.U \ offSet (H f))
    AEMeasurable H b.law ∧
    (∀ᵐ f ∂b.law, IsCompact (offSet (H f)) ∧ (offSet (H f)).Nonempty ∧ offSet (H f) ⊆ points b.U ∧
      b.allowed (A f)) ∧
    Containment b b.law id A ∧
    ∃ M : Fld b.U → Fld b.U, LocalRecord b H A M := by
  intro H A
  have hq : flowing p.q := ⟨hp.1, hk⟩
  have := (show Bgd b p from hb.imp And.left id).isProb hp hq
  obtain ⟨h1, h2, h3, -⟩ := offStopped_local hb hp hk h0 hu hF hT hpos
  obtain ⟨G, R, -⟩ := seenRecord_line hb hp hk hF hT hpos
  exact ⟨h1, h2, h3, R.exists_mean (valid_of_core hb hq) (plane_of_core hb hq)⟩

end IGBlueprint.PrintedP5
