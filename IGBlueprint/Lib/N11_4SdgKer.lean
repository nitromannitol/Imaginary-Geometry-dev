import IGBlueprint.Lib.N11_4SdgDefs
import IGBlueprint.Lib.N11_4RgdPts
import IGBlueprint.Lib.N11_4RfcLus

/-! # Node 11.4, the walk side: the law of the arrival is a kernel

`under_awl`: by `DetStep` the law of the rest depends on the path only. `arrival_ker`: with the graph of `CodeStep`, over a Borel family of passes, it is a finite kernel. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N3_2 (BankMap fillChart)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk)

variable {A : Scheme} {Φ : Strand A} {t : Side} {w : Wall} {φ : SphereMap} {P : Curve}

theorem under_good {c : Cursor} {z b : Curve} {d : ChordData} (h : Under t w φ Φ P c z b d) : d.good := by
  rw [h.stroke.dom]; exact S2_good h.stroke.gate.good
where S2_good {g : ChordData} (h : g.good) : (zoomData Φ.J₁.e (-(ht Φ)) g).good := N11_4ProtectedStroke.good_zoom h _ _

theorem tidy_congr {φ : SphereMap} {c c' : Cursor} (h : EqOn c.chart c'.chart (closure half)) (hw : c.w = c'.w) :
    (tidyData φ c).w = (tidyData φ c').w ∧ EqOn (tidyData φ c).f (tidyData φ c').f (closure half) :=
  ⟨congrArg tidy hw, fun p hp => congrArg φ (h hp)⟩

/-- Word and chart of the domain do not depend on the stroke. -/
theorem under_dom (H : DetStep) (hk : ordinary Φ.k) (hw : w.valid) (hφ : Cht φ) {c c' : Cursor} {z b z' b' : Curve} {d d' : ChordData}
    (h : Under t w φ Φ P c z b d) (h' : Under t w φ Φ P c' z' b' d') : d'.w = d.w ∧ EqOn d'.f d.f (closure half) := by
  obtain ⟨e1, e2, rfl⟩ := H Φ hk t w φ hw hφ P c z b d c' z' b' d' h h'
  obtain ⟨a1, a2⟩ := tidy_congr (φ := φ) e1 e2
  rw [h.stroke.dom, h'.stroke.dom]
  obtain ⟨g, v, hg, -, hs⟩ := h.back.stage
  have m : ∀ p ∈ closure half, StrongMarkov.segChart b p ∈ closure half := fun p hp => by
    obtain ⟨m1, -⟩ := N11_3Fin.zip_maps hg hs.1
    have e : StrongMarkov.segChart (g.segment v) p = g.zipChart v p := StrongMarkov.segChart_spec hg hs.1 hp
    rw [hs.2.2]; exact e ▸ m1 hp
  refine ⟨?_, fun p hp => ?_⟩
  · show StrongMarkov.segWord (tidyData φ c').w b = StrongMarkov.segWord (tidyData φ c).w b
    rw [a1]
  · show dilation _ (dilation _ ((tidyData φ c').f (StrongMarkov.segChart b p))) = dilation _ (dilation _ ((tidyData φ c).f (StrongMarkov.segChart b p)))
    rw [a2 (m p hp)]

theorem awl_congr (hk : ordinary Φ.k) {d d' : ChordData} (hd : d.good) (hw : d'.w = d.w) (hf : EqOn d'.f d.f (closure half)) :
    N11_4Sda.awl Φ d' = N11_4Sda.awl Φ d :=
  N11_4Rgd.complete_congr (d := zoomData Φ.J₁.e (ht Φ) d) (e := zoomData Φ.J₁.e (ht Φ) d') hk
    (N11_4ProtectedStroke.good_zoom hd _ _) hw (fun p hp => congrArg (dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ)))) (hf hp)) _

/-- The good pairs of an environment and a path. -/
def comes {Y : Type} (Φ : Strand A) (t : Side) (V : Set Y) (w : Y → Wall) (φ : Y → SphereMap) : Set (Y × Curve) :=
  {q | q.1 ∈ V ∧ ∃ c z b d, Under t (w q.1) (φ q.1) Φ q.2 c z b d}

/-- **The law of the arrival is a kernel.** -/
theorem arrival_ker (H4 : DetStep) (H5 : CodeStep) (hk : ordinary Φ.k) (hT : Φ.F₁.F.outer.valid) (t : Side) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] {V : Set Y} {w : Y → Wall} {φ : Y → SphereMap} {f : Y × Sph → Sph} (hV : Ana V) (mw : Measurable w) (mf : Measurable f)
    (h : ∀ v ∈ V, (w v).valid ∧ Cht (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half)) :
    Ana (comes Φ t V w φ) ∧ ∃ κ : Kernel (Y × Curve) Curve, IsFiniteKernel κ ∧
      ∀ v ∈ V, ∀ P c z b d, Under t (w v) (φ v) Φ P c z b d → κ (v, P) = N11_4Sda.awl Φ d := by
  have aR := H5 Φ hk t Y V w φ f hV mw mf h
  have aB : Ana (comes Φ t V w φ) := by
    convert aR.proj using 1
    ext ⟨v, P⟩
    exact ⟨fun ⟨h1, c, z, b, d, h2⟩ => ⟨(d.w, bk d.f), h1, c, z, b, d, h2, rfl, rfl⟩, fun ⟨_, h1, c, z, b, d, h2, _, _⟩ => ⟨h1, c, z, b, d, h2⟩⟩
  refine ⟨aB, ?_⟩
  let d₀ : comes Φ t V w φ → ChordData := fun x => x.2.2.choose_spec.choose_spec.choose_spec.choose
  have hd₀ : ∀ x : comes Φ t V w φ, ∃ c z b, Under t (w x.1.1) (φ x.1.1) Φ x.1.2 c z b (d₀ x) := fun x =>
    ⟨_, _, _, x.2.2.choose_spec.choose_spec.choose_spec.choose_spec⟩
  let o : comes Φ t V w φ → Word × BankMap := fun x => ((d₀ x).w, bk (d₀ x).f)
  have mo : Measurable o := by
    refine N11_4Rfc.meas_graph aB (R := {p : comes Φ t V w φ × (Word × BankMap) | p.1.1.1 ∈ V ∧ ∃ c z b d,
      Under t (w p.1.1.1) (φ p.1.1.1) Φ p.1.1.2 c z b d ∧ p.2.1 = d.w ∧ p.2.2 = bk d.f})
      (aR.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)) fun x p => ⟨?_, ?_⟩
    · rintro ⟨hv, c, z, b, d, hu, e1, e2⟩
      obtain ⟨c', z', b', hu'⟩ := hd₀ x
      obtain ⟨a1, a2⟩ := under_dom H4 hk (h _ hv).1 (h _ hv).2.1 hu' hu
      exact Prod.ext (e1.trans a1) (e2.trans (N8_1Fin.bk_congr a2))
    · rintro rfl
      obtain ⟨c', z', b', hu'⟩ := hd₀ x
      exact ⟨x.2.1, c', z', b', _, hu', rfl, rfl⟩
  obtain ⟨B, mB, hB⟩ : ∃ B : Y × Curve → Word × BankMap, Measurable B ∧ o = B ∘ Subtype.val := Measurable.exists_eq_measurable_comp mo
  have h1 : ∀ x (hx : x ∈ comes Φ t V w φ), B x = o ⟨x, hx⟩ := fun x hx => (congrFun hB ⟨x, hx⟩).symm
  let g : Y × Curve → ChordData := fun x => ⟨(B x).1, fillChart (B x).2⟩
  have hg : ∀ x (hx : x ∈ comes Φ t V w φ), (g x).w = (d₀ ⟨x, hx⟩).w ∧ EqOn (g x).f (d₀ ⟨x, hx⟩).f (closure half) := fun x hx => by
    obtain ⟨c, z, b, hu⟩ := hd₀ ⟨x, hx⟩
    refine ⟨congrArg Prod.fst (h1 x hx), fun p hp => ?_⟩
    show fillChart (B x).2 p = _
    rw [h1 x hx]; exact fill_bk (under_good hu).2.1.2 hp
  have F : N11_4Rgd.ChordFam (comes Φ t V w φ) fun x => zoomData Φ.J₁.e (ht Φ) (g x) := by
    refine N11_4Rgd.ChordFam.zoom ⟨aB, fun x hx => ?_, ⟨fun x => (B x).1, measurable_fst.comp mB, fun _ _ => rfl⟩,
      ⟨fun p => fillChart (B p.1).2 p.2, N11_4Rgd.meas_fill.comp (((measurable_snd.comp mB).comp measurable_fst).prodMk measurable_snd),
        fun _ _ _ _ => rfl⟩⟩ _ _
    obtain ⟨c, z, b, hu⟩ := hd₀ ⟨x, hx⟩
    exact N11_4Gate.good_congr (hg x hx).1 (hg x hx).2 (under_good hu)
  obtain ⟨κ, fκ, hκ⟩ := F.arrival hk hT
  refine ⟨κ, fκ, fun v hv P c z b d hu => ?_⟩
  have hx : (v, P) ∈ comes Φ t V w φ := ⟨hv, c, z, b, d, hu⟩
  obtain ⟨c', z', b', hu'⟩ := hd₀ ⟨_, hx⟩
  obtain ⟨a1, a2⟩ := under_dom H4 hk (h _ hv).1 (h _ hv).2.1 hu hu'
  rw [hκ _ hx]
  exact awl_congr hk (under_good hu) ((hg _ hx).1.trans a1) fun p hp => ((hg _ hx).2 hp).trans (a2 hp)

end IGBlueprint.Lib.N11_4Sdg
