import IGBlueprint.Lib.N43_1FinGr
import IGBlueprint.Lib.N27_3FinRead

/-!
# Node 43.1: countable bases of window pairs

`Basis N w`: a countable list of pairs `W ⋐ O ⋐ N` of connected windows such that between a compact
connected set and an open set there is a pair. `exists_basis`: rational bases. `Basis.sub`: the pairs
inside a smaller open set; `Basis.image`: images under homeomorphisms.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint
open IGBlueprint.Lib.N27_3Fin (Rat3 rb Bq mem_Bq exists_rb)

/-- A pair of nested connected windows in `N`. -/
structure Pair (N : Set ℂ) (w : Window × Window) : Prop where
  c1 : IsConnected (points w.1)
  c2 : IsConnected (points w.2)
  ins : insideCompactly w.1 w.2
  cpt : IsCompact (closure (points w.2))
  sub : closure (points w.2) ⊆ N

theorem Pair.inside {N : Set ℂ} {w : Window × Window} (h : Pair N w) {U : Window}
    (hU : N ⊆ points U) : insideCompactly w.2 U := ⟨h.cpt, h.sub.trans hU⟩

theorem Pair.mono {N N' : Set ℂ} {w : Window × Window} (h : Pair N w)
    (hs : closure (points w.2) ⊆ N') : Pair N' w := ⟨h.c1, h.c2, h.ins, h.cpt, hs⟩

structure Basis {ι : Type} (N : Set ℂ) (w : ι → Window × Window) : Prop where
  pair : ∀ l, Pair N (w l)
  ex : ∀ K D : Set ℂ, IsCompact K → IsConnected K → IsOpen D → K ⊆ D → D ⊆ N →
    ∃ l, K ⊆ points (w l).1 ∧ closure (points (w l).2) ⊆ D

/-- **A connected rational window between a compact connected set and an open set.** -/
theorem exists_conn {K D : Set ℂ} (hK : IsCompact K) (hc : IsConnected K) (hD : IsOpen D)
    (h : K ⊆ D) : ∃ F : Rat3, K ⊆ points (Bq F) ∧ closure (points (Bq F)) ⊆ D ∧
      IsConnected (points (Bq F)) ∧ IsCompact (closure (points (Bq F))) := by
  classical
  choose! c hc1 hc2 using fun z (hz : z ∈ K) => exists_rb hD (h hz)
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover' (fun z _ => rb (c z)) fun z hz =>
    isOpen_ball.mem_nhds (hc1 z hz)
  set F : Rat3 := t.image (fun z : K => c z.1) with hF
  have hmem : ∀ z, z ∈ points (Bq F) ↔ ∃ y ∈ t, z ∈ rb (c y) := fun z => by
    rw [mem_Bq, hF]
    constructor
    · rintro ⟨d, hd, hz⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hd
      exact ⟨y, hy, hz⟩
    · rintro ⟨y, hy, hz⟩
      exact ⟨_, Finset.mem_image_of_mem _ hy, hz⟩
  have hsub : K ⊆ points (Bq F) := fun z hz => by
    obtain ⟨y, hy, h1⟩ := mem_iUnion₂.1 (hcov hz)
    exact (hmem z).2 ⟨y, hy, h1⟩
  have hun : points (Bq F) = ⋃ y ∈ t, rb (c y) := by
    ext z; rw [hmem]; simp
  have hcl : closure (points (Bq F)) = ⋃ y ∈ t, closure (rb (c y)) := by
    rw [hun]; exact t.closure_biUnion fun y => rb (c y.1)
  refine ⟨F, hsub, ?_, ?_, ?_⟩
  · rw [hcl]
    exact iUnion₂_subset fun y _ => hc2 y y.2
  · obtain ⟨x0, hx0⟩ := hc.nonempty
    refine ⟨⟨x0, hsub hx0⟩, ?_⟩
    have h1 : points (Bq F) = ⋃ y : t, (K ∪ rb (c y.1)) := by
      ext z
      rw [mem_iUnion]
      constructor
      · intro hz
        obtain ⟨y, hy, h2⟩ := (hmem z).1 hz
        exact ⟨⟨y, hy⟩, Or.inr h2⟩
      · rintro ⟨y, h2 | h2⟩
        · exact hsub h2
        · exact (hmem z).2 ⟨y.1, y.2, h2⟩
    rw [h1]
    refine isPreconnected_iUnion ⟨x0, mem_iInter.2 fun y => Or.inl hx0⟩ fun y => ?_
    exact IsPreconnected.union (y.1 : ℂ) y.1.2 (hc1 _ y.1.2) hc.isPreconnected
      (convex_ball _ _).isPreconnected
  · rw [hcl]
    exact t.isCompact_biUnion fun y _ => isBounded_ball.isCompact_closure

/-- The rational pairs of a set. -/
abbrev RatIx (N : Set ℂ) : Type := {F : Rat3 × Rat3 // Pair N (Bq F.1, Bq F.2)}

def ratW (N : Set ℂ) (i : RatIx N) : Window × Window := (Bq i.1.1, Bq i.1.2)

theorem ratW_basis (N : Set ℂ) : Basis N (ratW N) := by
  refine ⟨fun i => i.2, fun K D hK hc hD hKD hDN => ?_⟩
  obtain ⟨G, g1, g2, g3, g4⟩ := exists_conn hK hc hD hKD
  obtain ⟨F, f1, f2, f3, f4⟩ := exists_conn hK hc (Bq G).isOpen g1
  exact ⟨⟨(F, G), f3, g3, ⟨f4, f2⟩, g4, g2.trans hDN⟩, f1, g2⟩

theorem Basis.sub {ι : Type} {N N' : Set ℂ} {w : ι → Window × Window} (h : Basis N w) (hN : N' ⊆ N) :
    Basis N' fun i : {l // closure (points (w l).2) ⊆ N'} => w i.1 := by
  refine ⟨fun i => (h.pair i.1).mono i.2, fun K D hK hc hD hKD hDN => ?_⟩
  obtain ⟨l, h1, h2⟩ := h.ex K D hK hc hD hKD (hDN.trans hN)
  exact ⟨⟨l, h2.trans hDN⟩, h1, h2⟩

/-- The image of a window under a chart. -/
def imW (f : ℂ → ℂ) (W : Window) : Window := win (f '' points W)

section Image

variable {N N' : Set ℂ} {f g : ℂ → ℂ}

/-- A homeomorphism between open sets. -/
structure Homeo (N N' : Set ℂ) (f g : ℂ → ℂ) : Prop where
  o1 : IsOpen N
  o2 : IsOpen N'
  c1 : ContinuousOn f N
  c2 : ContinuousOn g N'
  m1 : MapsTo f N N'
  m2 : MapsTo g N' N
  i1 : ∀ z ∈ N, g (f z) = z
  i2 : ∀ z ∈ N', f (g z) = z

theorem Homeo.symm (h : Homeo N N' f g) : Homeo N' N g f :=
  ⟨h.o2, h.o1, h.c2, h.c1, h.m2, h.m1, h.i2, h.i1⟩

theorem Homeo.image_eq (h : Homeo N N' f g) {A : Set ℂ} (hA : A ⊆ N) : f '' A = N' ∩ g ⁻¹' A := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨h.m1 (hA hz), by rw [mem_preimage, h.i1 z (hA hz)]; exact hz⟩
  · rintro ⟨h1, h2⟩
    exact ⟨g w, h2, h.i2 w h1⟩

theorem Homeo.isOpen (h : Homeo N N' f g) {A : Set ℂ} (hA : A ⊆ N) (ho : IsOpen A) :
    IsOpen (f '' A) := by
  rw [h.image_eq hA]; exact h.c2.isOpen_inter_preimage h.o2 ho

theorem Homeo.points_imW (h : Homeo N N' f g) {W : Window} (hA : points W ⊆ N) :
    points (imW f W) = f '' points W := (h.isOpen hA W.isOpen).interior_eq

theorem Homeo.closure_image (h : Homeo N N' f g) {A : Set ℂ} (hc : IsCompact (closure A))
    (hA : closure A ⊆ N) : closure (f '' A) = f '' closure A :=
  subset_antisymm (closure_minimal (image_mono subset_closure)
    (hc.image_of_continuousOn (h.c1.mono hA)).isClosed) (h.c1.mono hA).image_closure

theorem Homeo.pair (h : Homeo N N' f g) {w : Window × Window} (hw : Pair N w) :
    Pair N' (imW f w.1, imW f w.2) := by
  have h2 : points w.2 ⊆ N := subset_closure.trans hw.sub
  have h1 : points w.1 ⊆ N := subset_closure.trans (hw.ins.2.trans h2)
  have e2 := h.points_imW h2
  have e1 := h.points_imW h1
  have c2 := h.closure_image hw.cpt hw.sub
  have c1 := h.closure_image hw.ins.1 (hw.ins.2.trans h2)
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · show IsConnected (points (imW f w.1)); rw [e1]; exact hw.c1.image _ (h.c1.mono h1)
  · show IsConnected (points (imW f w.2)); rw [e2]; exact hw.c2.image _ (h.c1.mono h2)
  · show IsCompact (closure (points (imW f w.1))); rw [e1, c1]
    exact hw.ins.1.image_of_continuousOn (h.c1.mono (hw.ins.2.trans h2))
  · show closure (points (imW f w.1)) ⊆ points (imW f w.2); rw [e1, c1, e2]
    exact image_mono hw.ins.2
  · show IsCompact (closure (points (imW f w.2))); rw [e2, c2]
    exact hw.cpt.image_of_continuousOn (h.c1.mono hw.sub)
  · show closure (points (imW f w.2)) ⊆ N'; rw [e2, c2]
    rintro _ ⟨z, hz, rfl⟩; exact h.m1 (hw.sub hz)

theorem Homeo.basis (h : Homeo N N' f g) {ι : Type} {w : ι → Window × Window} (hw : Basis N w) :
    Basis N' fun l => (imW f (w l).1, imW f (w l).2) := by
  refine ⟨fun l => h.pair (hw.pair l), fun K D hK hc hD hKD hDN => ?_⟩
  have hK' : K ⊆ N' := hKD.trans hDN
  obtain ⟨l, h1, h2⟩ := hw.ex (g '' K) (g '' D) (hK.image_of_continuousOn (h.c2.mono hK'))
    (hc.image _ (h.c2.mono hK')) (h.symm.isOpen hDN hD) (image_mono hKD)
    (by rintro _ ⟨z, hz, rfl⟩; exact h.m2 (hDN hz))
  have hp := hw.pair l
  have s2 : points (w l).2 ⊆ N := subset_closure.trans hp.sub
  have s1 : points (w l).1 ⊆ N := subset_closure.trans (hp.ins.2.trans s2)
  refine ⟨l, ?_, ?_⟩
  · show K ⊆ points (imW f (w l).1)
    rw [h.points_imW s1]
    exact fun z hz => ⟨g z, h1 ⟨z, hz, rfl⟩, h.i2 z (hK' hz)⟩
  · show closure (points (imW f (w l).2)) ⊆ D
    rw [h.points_imW s2, h.closure_image hp.cpt hp.sub]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h2 hy
    rwa [h.i2 z (hDN hz)]

end Image

end IGBlueprint.Lib.N43_1Fin
