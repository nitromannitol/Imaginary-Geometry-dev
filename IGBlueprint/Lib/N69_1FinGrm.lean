import IGBlueprint.Lib.N69_1FinCha
import IGBlueprint.Lib.N69_1FinMap
import IGBlueprint.Lib.N69_1FinDefs
import IGBlueprint.Lib.N66_1FinGeo
import IGBlueprint.Lib.N60_4FinLst
import IGBlueprint.Lib.N64_5FinWek

/-!
# Node 69.1: the banks near the target in the logarithmic coordinate

`Grm`: near the target the banks are the images of the beginnings of two lines. `Erl`: a chamber with both arcs in this beginning. `Grm.ear`: the whole
chamber is near the target. `Grm.rim`: its boundary is on the two lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_2 (properLine_deck)
open IGBlueprint.Lib.N47_2Fin (front_rim edge_times)
open IGBlueprint.Lib.N66_1Fin (cht gc_pt cel cel_pt cel_open out_inj disk_occ rim_closed)

/-- The sheet of a bank. -/
def sh (a c : Passage) (m : ℤ) : Side → ℝ → ℂ
  | .right => a.pos
  | .left => deck m ∘ c.pos

/-- **The banks near the target.** -/
structure Grm (u : ℂ) (Z : BankPair) (X : Curve) (a c : Passage) (m : ℤ) (b T T' : ℝ) (κ : Side → ℝ → ℝ) : Prop where
  hu : u ∈ H
  occ : Z.occupiedAt u X
  pr : Pr a c
  om : ∀ ζ : ℂ, ζ.re < b → ζ ∈ Om u
  T0 : 0 < T
  TT : T ≤ T'
  T1 : T' < 1
  run : ∀ s, ∀ t ∈ Ioo 0 T', sh a c m s (κ s t) ∈ Om u ∧ (Z s).run t = pt (Mm u (sh a c m s (κ s t)))
  km : ∀ s, StrictMonoOn (κ s) (Ioo 0 T')
  low : ∀ s, ∀ t ∈ Ioo 0 T, (sh a c m s (κ s t)).re < b - 1
  sur : ∀ s x, (sh a c m s x).re < b → ∃ t ∈ Ioo 0 T', κ s t = x
  dwn : ∀ s, ∀ t ∈ Ioo 0 T', ∀ x < κ s t, ∃ t' ∈ Ioo 0 T', κ s t' = x
  fra : ∀ x₁ x₂ : ℝ, x₁ < x₂ → ∃ x ∈ Ioo x₁ x₂, a.pos x ∉ range c.pos ∧ a.pos x ∉ range (deck (-1) ∘ c.pos)
  frc : ∀ x₁ x₂ : ℝ, x₁ < x₂ → ∃ x ∈ Ioo x₁ x₂, c.pos x ∉ range a.pos ∧ c.pos x ∉ range (deck 1 ∘ a.pos)

/-- **A chamber near the target**, with the times of its two ends on the banks. -/
structure Erl (Z : BankPair) (C : Chamber) (T : ℝ) (l e : Side → ℝ) : Prop where
  disk : C ∈ Z.disks
  l0 : ∀ s, 0 < l s
  le : ∀ s, l s < e s
  eT : ∀ s, e s < T
  rl : ∀ s, (Z s).run (l s) = C.leave
  re : ∀ s, (Z s).run (e s) = C.enter
  op : ∀ s, (Z.across C s).openTrace = (Z s).run '' Ioo (l s) (e s)

variable {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {m : ℤ} {b T T' : ℝ} {κ : Side → ℝ → ℝ} {C : Chamber} {l e : Side → ℝ} {f : SphereMap}

/-- The chart of a chamber in the logarithmic coordinate. -/
def Lc (u : ℂ) (f : SphereMap) (z : ℂ) : ℂ := lg u (localCoord f z)

theorem Erl.front (E : Erl Z C T l e) {x : Sph} (hx : x ∈ frontier C.U) : ∃ s, ∃ t ∈ Icc (l s) (e s), x = (Z s).run t := by
  rcases N47_2Fin.front_cases E.disk hx with rfl | rfl | ⟨s, h⟩
  · exact ⟨.left, _, ⟨le_rfl, (E.le _).le⟩, (E.rl _).symm⟩
  · exact ⟨.left, _, ⟨(E.le _).le, le_rfl⟩, (E.re _).symm⟩
  · rw [E.op s] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact ⟨s, t, Ioo_subset_Icc_self ht, rfl⟩

namespace Grm
variable (G : Grm u Z X a c m b T T' κ)
include G

omit G in
theorem sub {s : Side} (E : Erl Z C T l e) {t : ℝ} (ht : t ∈ Icc (l s) (e s)) : t ∈ Ioo 0 T := ⟨(E.l0 s).trans_le ht.1, ht.2.trans_lt (E.eT s)⟩

theorem sub' {t : ℝ} (ht : t ∈ Ioo 0 T) : t ∈ Ioo 0 T' := ⟨ht.1, ht.2.trans_le G.TT⟩

theorem out {s : Side} {t : ℝ} (ht : t ∈ Ioo 0 T') : coverOut u ((Z s).run t) = pt (ctr u + Complex.exp (sh a c m s (κ s t))) := by
  rw [(G.run s t ht).2, over_mm G.hu (G.run s t ht).1]

theorem lgr {s : Side} {t : ℝ} (ht : t ∈ Ioo 0 T') : value ((Z s).run t) ∈ H ∧ lg u (value ((Z s).run t)) = sh a c m s (κ s t) := by
  rw [(G.run s t ht).2]
  exact lg_mm G.hu (G.run s t ht).1

/-- The chart in the coordinate of the cover. -/
theorem chr (hC : C ∈ Z.disks) (hf : Z.fits C f) {z : ℂ} (hz : z ∈ H) :
    localCoord f z ∈ H ∧ f (pt z) = pt (localCoord f z) ∧ pt (localCoord f z) ∈ C.U ∧ coverOut u (f (pt z)) = pt (ctr u + Complex.exp (Lc u f z)) := by
  have h := cht (d := ⟨f, fun _ _ => 0, wallB 0⟩) G.hu G.occ hC hf
  have h1 := h.eq z hz
  have h2 : pt (localCoord f z) ∈ C.U := by
    rw [(N38_1Fin.frontier_strip hf.1).2.2, ← show f (pt z) = _ from h1]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨h.maps hz, h1, h2, ?_⟩
  rw [show f (pt z) = _ from h1, over_lg G.hu (h.maps hz)]; rfl

omit G in
theorem closU (hC : C ∈ Z.disks) : closure C.U ⊆ Z.closed := by
  intro x hx
  by_cases h : x ∈ C.U
  · exact Or.inl (disk_occ hC h)
  · exact rim_closed Z (front_rim hC ⟨hx, fun hi => h (interior_subset hi)⟩)

theorem outc (hC : C ∈ Z.disks) : ContinuousOn (coverOut u) (closure C.U) :=
  (N66_1Fin.out_cont G.hu).comp_continuousOn (G.occ.2.1.mono (closU hC))

/-- **The chamber is near the target.** -/
theorem ear' (E : Erl Z C T l e) (hf : Z.fits C f) {z : ℂ} (hz : z ∈ H) : (Lc u f z).re ≤ b - 1 := by
  have hC := E.disk
  set d : RoundCell := ⟨f, fun _ _ => 0, wallB 0⟩ with hd
  have hp : pt '' cel d u = coverOut u '' C.U := cel_pt (d := d) G.hu G.occ hC hf
  have ho : IsOpen (coverOut u '' C.U) := by
    rw [← hp]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (cel_open (d := d) G.hu G.occ hC hf)
  have hin := N60_4Fin.in_ball (c := ctr u) (r := Real.exp (b - 1)) ho (by rw [← hp]; rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw) (Real.exp_pos _).le ?_
  · obtain ⟨-, h1, h2, h3⟩ := G.chr hC hf hz
    obtain ⟨w, hw, ew⟩ : pt (ctr u + Complex.exp (Lc u f z)) ∈ N60_4Fin.disk (ctr u) (Real.exp (b - 1)) := hin ⟨_, h2, by rw [← h1, h3]⟩
    rw [OnePoint.coe_injective ew, mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, Real.exp_le_exp] at hw
    exact hw
  · intro y hy
    have h1 : IsClosed (coverOut u '' closure C.U) := (isClosed_closure.isCompact.image_of_continuousOn (G.outc hC)).isClosed
    obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono subset_closure) h1 hy.1
    have hxU : x ∉ C.U := fun h => hy.2 (by rw [ho.interior_eq]; exact ⟨x, h, rfl⟩)
    obtain ⟨s, t, ht, rfl⟩ := E.front ⟨hx, fun h => hxU (interior_subset h)⟩
    have ht' := sub E ht
    refine ⟨_, ?_, (G.out (G.sub' ht')).symm⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, Real.exp_le_exp]
    exact (G.low s t ht').le

theorem ear (E : Erl Z C T l e) (hf : Z.fits C f) {z : ℂ} (hz : z ∈ H) : (Lc u f z).re < b := by linarith [G.ear' E hf hz]

/-- The chamber avoids all sheets. -/
theorem off (E : Erl Z C T l e) (hf : Z.fits C f) (s : Side) (j : ℤ) : Disjoint (Lc u f '' H) (range (deck j ∘ sh a c m s)) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨x, hx⟩
  have hx : deck j (sh a c m s x) = Lc u f z := hx
  have h1 : (sh a c m s x).re < b := by
    have := G.ear E hf hz
    rw [← hx] at this
    simpa [deck] using this
  obtain ⟨t, ht, rfl⟩ := G.sur s x h1
  obtain ⟨-, h2, h3, h4⟩ := G.chr E.disk hf hz
  rw [← hx, N29_5Fin.exp_deck, ← G.out ht] at h4
  have h5 := out_inj G.hu h4
  obtain ⟨p, -, hp⟩ := G.occ.2.2.2.1 C E.disk
  have h6 : coverDisk u (f (pt z)) ∈ disc \ coverDisk u '' Z.rim :=
    connectedComponentIn_subset _ _ (hp ▸ ⟨_, h3, by rw [h2]⟩ : coverDisk u (f (pt z)) ∈ connectedComponentIn _ p)
  refine h6.2 ⟨(Z s).run t, ?_, h5.symm⟩
  have h7 : (Z s).run t ∈ (Z s).trace := N47_2Fin.run_mem _ ⟨ht.1.le, (ht.2.trans G.T1).le⟩
  cases s
  · exact Or.inl h7
  · exact Or.inr h7

theorem diffL (hC : C ∈ Z.disks) (hf : Z.fits C f) : DifferentiableOn ℂ (Lc u f) H := by
  have h := cht (d := ⟨f, fun _ _ => 0, wallB 0⟩) G.hu G.occ hC hf
  exact (lg_diff G.hu).comp h.diff h.maps

theorem injL (hC : C ∈ Z.disks) (hf : Z.fits C f) : InjOn (Lc u f) H := fun x hx y hy h => by
  obtain ⟨h1, h2, -⟩ := G.chr hC hf hx
  obtain ⟨h3, h4, -⟩ := G.chr hC hf hy
  have h5 : localCoord f x = localCoord f y := lg_inj G.hu h1 h3 h
  have h6 := hf.1.2 (subset_closure ⟨x, hx, rfl⟩) (subset_closure ⟨y, hy, rfl⟩) (h2.trans ((congrArg pt h5).trans h4.symm))
  exact OnePoint.coe_injective h6

/-- **Limits at the boundary.** -/
theorem limB (E : Erl Z C T l e) (hf : Z.fits C f) {ι : Type*} {F : Filter ι} {z : ι → ℂ} (hz : ∀ᶠ i in F, z i ∈ H) {q : Sph} (hq : q ∈ closure half)
    (h : Tendsto (fun i => pt (z i)) F (𝓝 q)) {s : Side} {t : ℝ} (ht : t ∈ Icc (l s) (e s)) (hv : f q = (Z s).run t) :
    Tendsto (fun i => Lc u f (z i)) F (𝓝 (sh a c m s (κ s t))) := by
  have ht' := G.sub' (sub E ht)
  obtain ⟨h1, h2⟩ := G.lgr (s := s) ht'
  have h3 : Tendsto (fun i => f (pt (z i))) F (𝓝 ((Z s).run t)) := by
    rw [← hv]
    refine (hf.1.1.1.2 q hq).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩)
    filter_upwards [hz] with i hi using subset_closure ⟨_, hi, rfl⟩
  have h4 : (Z s).run t = pt (value ((Z s).run t)) := by rw [(G.run s t ht').2]; rfl
  rw [h4] at h3
  have h5 := (lg_diff G.hu).continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds h1)
  have h6 := h5.tendsto.comp (value_tend h3)
  rw [h2] at h6
  exact h6

/-- **The boundary of the chamber is on the two lines.** -/
theorem rim (E : Erl Z C T l e) (hf : Z.fits C f) : closure (Lc u f '' H) ⊆ Lc u f '' H ∪ (range a.pos ∪ range (deck m ∘ c.pos)) := by
  intro v hv
  obtain ⟨F, hF, h1, h2⟩ : ∃ F : Ultrafilter ℂ, True ∧ (∀ᶠ z in (F : Filter ℂ), z ∈ H) ∧ Tendsto (Lc u f) F (𝓝 v) := by
    have h3 : (comap (Lc u f) (𝓝 v) ⊓ 𝓟 H).NeBot := by
      rw [inf_principal_neBot_iff]
      rintro U ⟨O, hO, hU⟩
      obtain ⟨_, h4, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hv O hO
      exact ⟨z, hU h4, hz⟩
    have h4 := Ultrafilter.of_le (comap (Lc u f) (𝓝 v) ⊓ 𝓟 H)
    exact ⟨Ultrafilter.of _, trivial, h4 (mem_inf_of_right (mem_principal_self _)), tendsto_iff_comap.2 (h4.trans inf_le_left)⟩
  obtain ⟨q, -, hq⟩ := (isCompact_univ (X := Sph)).ultrafilter_le_nhds (F.map (fun z => pt z)) (by simp)
  have h5 : Tendsto (fun z : ℂ => pt z) F (𝓝 q) := hq
  have h6 : q ∈ closure half := mem_closure_of_tendsto h5 (by filter_upwards [h1] with z hz using ⟨z, hz, rfl⟩)
  by_cases h7 : q ∈ half
  · obtain ⟨z, hz, rfl⟩ := h7
    refine Or.inl ⟨z, hz, ?_⟩
    have h8 : Tendsto (fun z : ℂ => z) F (𝓝 z) := value_tend h5
    exact tendsto_nhds_unique (((G.diffL E.disk hf).continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hz)).tendsto.comp h8) h2
  · have h8 : f q ∈ frontier C.U := by
      rw [(N38_1Fin.frontier_strip hf.1).1]
      exact ⟨q, ⟨h6, fun h => h7 (interior_subset h)⟩, rfl⟩
    obtain ⟨s, t, ht, h9⟩ := E.front h8
    have h10 := tendsto_nhds_unique (G.limB E hf h1 h6 h5 ht h9) h2
    right
    cases s
    · exact Or.inr ⟨_, h10⟩
    · exact Or.inl ⟨_, h10⟩

end Grm

end IGBlueprint.Lib.N69_1Fin
