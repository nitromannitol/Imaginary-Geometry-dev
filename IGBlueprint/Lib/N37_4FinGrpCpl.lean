import IGBlueprint.Lib.N37_4FinGrpPln
import IGBlueprint.Lib.N37_4FinGrpDet
import IGBlueprint.Lib.N37_4FinGau
import IGBlueprint.Lib.N29_8PropCoup

/-!
# Node 37.4, `LocalStep`: a change of the field in the domain

`exists_linked`: for countably many smooth functions `ψ i` there is a set of good samples `(a, q, h)`, of full measure, such that any two good
samples `(a, q, h)`, `(a, q', h + ψ i)` with the same first ray are linked in all windows, for the support of `ψ i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N29_8Geo
open IGBlueprint.Lib.N28_4Fin (Nice plaw cw Pr)
open IGBlueprint.Lib.N28_2Fin (exists_conditional_sample)

variable {p : Seed} {U V O : Window} {θ : Fin 2 → ℝ} {m : ℂ → ℝ}

theorem restrict_add_dir (hO : O ≤ U) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (h : Fld U) :
    restrictField O (h + dirFld U ψ 1) = restrictField O h + dirFld O ψ 1 := by
  refine N25_2.fld_ext fun φ => ?_
  show _ = restrictField O h φ + dirFld O ψ 1 φ
  rw [part_apply hO, part_apply hO]
  show h _ + dirFld U ψ 1 _ = _
  rw [dirFld_apply, dirFld_apply, InteractingSLE.GFF.coe_testIncl hO]

/-- The two changed fields agree in the window, up to the period. -/
theorem rel_bump (hp : p.good) (hO : O ≤ U) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) {h : Fld U} {g : PlaneField} {N : ℤ}
    (hN : restrictField O h = shift (restrictField O g) (N * p.r)) :
    ∃ N' : ℤ, restrictField O (h + dirFld U ψ 1) = shift (restrictField O (bump p ψ g)) (N' * p.r) := by
  obtain ⟨k, hk⟩ := bump_ex hp ψ g
  refine ⟨N - k, ?_⟩
  rw [hk, N29_12Fin.restrict_shift le_top, N25_2Pin.shift_shift, restrict_add_dir le_top, restrict_add_dir hO, hN, ← shift_add]
  congr 1
  push_cast; ring

/-- The sample `(a, q, h)` is read in the window by `G`. -/
def ReadIn (p : Seed) (θ : Fin 2 → ℝ) (U V O : Window) (G : ModField O p.r → Curve) (a q : Ray) (h : Fld U) : Prop :=
  ∀ i, N25_1Fin.Rg p U (![a, q] i) ∧ N28_2Fin.Fine U (![a, q] i) ∧
    G (reduceField p.r (restrictField O (moveField (around U 0) 0 (θ i * p.σ) h))) = (Ray.stop U V (![a, q] i)).exitPath V

theorem same_of_read {G : ModField O p.r → Curve} {a q : Ray} {h : Fld U} (H : ReadIn p θ U V O G a q h) (h0 : (0 : ℂ) ∈ points V)
    (hV : insideCompactly V U) (hO : O ≤ U) {g : PlaneField} {N : ℤ} (hN : restrictField O h = shift (restrictField O g) (N * p.r))
    {i : Fin 2} {e : PlaneRay} (he : Nice e)
    (hG : G (reduceField p.r (restrictField O (moveField ⊤ 0 (θ i * p.σ) g))) = e.exitPath V) : Same U V (![a, q] i) e.η := by
  obtain ⟨h1, h2, h3⟩ := H i
  refine same_of_exit h1 h2 h0 hV he ?_
  rw [← h3, ← hG, read_same hO hN]

/-- The properties of the two fields of the plane, in one window. -/
structure PlaneGood (p : Seed) (θ : Fin 2 → ℝ) (e : Fin 2 → PlaneField → PlaneRay) (V O : Window) (G : ModField O p.r → Curve)
    (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (g : PlaneField) : Prop where
  nice : ∀ i, Nice (e i g)
  nice' : ∀ i, Nice (e i (bump p ψ g))
  ln : Ln (e 0 g)
  past : ∀ T, (tsupport ψ.1 ⊆ ((e 1 g).trace T)ᶜ ∨ tsupport ψ.1 ⊆ ((e 1 (bump p ψ g)).trace T)ᶜ) → ∀ t ≤ T, (e 1 (bump p ψ g)).η t = (e 1 g).η t
  far : (∀ T, tsupport ψ.1 ⊆ ((e 0 g).trace T)ᶜ) → ∃ i j, Pair p (θ 0) (θ 1) (e 0 g) ((e 1 g).addIndex i) ∧
        Pair p (θ 0) (θ 1) (e 0 g) ((e 1 (bump p ψ g)).addIndex j) ∧
        ∀ l : Lens, l.based p (θ 0) (e 0 g).sequence → l.scaled → Disjoint l.physical (tsupport ψ.1) →
          l.transit p (θ 1) ((e 1 g).addIndex i).sequence = l.transit p (θ 1) ((e 1 (bump p ψ g)).addIndex j).sequence
  read : ∀ j, G (reduceField p.r (restrictField O (moveField ⊤ 0 (θ j * p.σ) g))) = (e j g).exitPath V
  read' : ∀ j, G (reduceField p.r (restrictField O (moveField ⊤ 0 (θ j * p.σ) (bump p ψ g)))) = (e j (bump p ψ g)).exitPath V

theorem ae_planeGood {S : Fin 2 → PlaneField → Ray} {e : Fin 2 → PlaneField → PlaneRay} (hpl : Pl p θ S e) (hp : p.good) (hk : p.q < 4)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) {G : ModField O p.r → Curve} (hG : Reads p V O G) (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    ∀ᵐ g ∂plaw p, PlaneGood p θ e V O G ψ g := by
  have h3 : ∀ᵐ g ∂plaw p, ∀ j, G (reduceField p.r (restrictField O (moveField ⊤ 0 (θ j * p.σ) g))) = (e j g).exitPath V :=
    ae_all_iff.2 fun j => hG.plane hp (hpl.law j)
  filter_upwards [plane_link hpl hp hk hd ψ, h3, ae_bump hp ψ h3] with g a1 a2 a3 using ⟨a1.1, a1.2.1, a1.2.2.1, a1.2.2.2.1, a1.2.2.2.2, a2, a3⟩

/-- The link in one window. -/
theorem linked_window (hp : p.good) {e : Fin 2 → PlaneField → PlaneRay} (hab : Pr V O) (hb : insideCompactly O U) {G : ModField O p.r → Curve}
    {ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)} {g : PlaneField} {a q q' : Ray} {h : Fld U} (H : ReadIn p θ U V O G a q h)
    (H' : ReadIn p θ U V O G a q' (h + dirFld U ψ 1)) (hg : PlaneGood p θ e V O G ψ g) (hgh : pfp p O g = pfp p O h) :
    Linked p (θ 0) (θ 1) U V (tsupport ψ.1) a q q' := by
  have hOU : O ≤ U := subset_closure.trans hb.2
  have hne : (points O).Nonempty := ⟨0, subset_closure.trans hab.2.2.2.1.2 hab.1⟩
  have hV : insideCompactly V U := ⟨hab.2.2.2.1.1, hab.2.2.2.1.2.trans hOU⟩
  obtain ⟨N, hN⟩ := fields_rel hp hne hgh
  obtain ⟨N', hN'⟩ := rel_bump hp hOU ψ hN
  exact ⟨e 0 g, e 1 g, e 1 (bump p ψ g), hg.nice 0, hg.ln, same_of_read (i := 0) H hab.1 hV hOU hN (hg.nice 0) (hg.read 0),
    same_of_read (i := 1) H hab.1 hV hOU hN (hg.nice 1) (hg.read 1),
    same_of_read (i := 1) H' hab.1 hV hOU hN' (hg.nice' 1) (hg.read' 1), hg.past, hg.far⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A field of the plane with the same local field. -/
theorem ae_partner (hp : p.good) (hU : properData U m) [IsProbabilityMeasure P] {h : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m)) (hab : Pr V O)
    (hO : insideCompactly O U) {q : PlaneField → Prop} (hq : ∀ᵐ g ∂plaw p, q g) : ∀ᵐ x ∂P, ∃ g, q g ∧ pfp p O g = pfp p O (h x) := by
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hne : (points O).Nonempty := ⟨0, subset_closure.trans hab.2.2.2.1.2 hab.1⟩
  have := N28_4Fin.isProb_plaw hp
  have hac : P.map (fun x => pfp p O (h x)) ≪ (plaw p).map (pfp p O) := by
    have h1 := pfp_ac hp hU.1 hU.2.2.2.2 hO hne
    rw [← hh.2, AEMeasurable.map_map_of_aemeasurable (measurable_pfp hp hne hOU).aemeasurable hh.1] at h1
    exact h1
  obtain ⟨J, hJ, hJ1, hJ2, hJe, hJx, -⟩ := exists_conditional_sample P (plaw p)
    ((measurable_pfp hp hne hOU).comp_aemeasurable hh.1) (measurable_pfp hp hne le_top) hac
  refine hJx (fun z => q z.2 ∧ pfp p O z.2 = pfp p O (h z.1)) ?_
  filter_upwards [hJe, ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hq)] with z a1 a2 using ⟨a2, a1⟩

/-- The rays of the sample are read in the window. -/
theorem ae_readIn (hp : p.good) (hk : p.q < 4) (hU : properData U m) {d : ConeSample p U Ω}
    (hs : ∀ i, RaySample (.proper U m) p P 0 (d.θ i) d.h (fun x => d.γ x i)) (hab : Pr V O) (hO : insideCompactly O U)
    {G : ModField O p.r → Curve} (hG : Reads p V O G) : ∀ᵐ x ∂P, ReadIn p d.θ U V O G (d.first x) (d.second x) (d.h x) := by
  filter_upwards [proper_facts hp hk hU hs hab hO hG] with x a1 i
  have e0 : around U 0 = U := N25_6Fin.around_zero U
  have e1 : ![d.first x, d.second x] i = d.γ x i := by fin_cases i <;> rfl
  have a3 := a1 i
  rw [e1]
  refine ⟨?_, ?_, ?_⟩
  · have := a3.1; rwa [e0] at this
  · have := a3.2.1; rwa [e0] at this
  · have := a3.2.2; rw [this, e0]

/-- The readings of all windows. -/
theorem exists_readings (hp : p.good) (hk : p.q < 4) : ∃ G : ∀ _ b : Finset (ℕ × ℕ), ModField (cw b) p.r → Curve,
    ∀ a b : Finset (ℕ × ℕ), Pr (cw a) (cw b) → Reads p (cw a) (cw b) (G a b) := by
  have hrd : ∀ a b : Finset (ℕ × ℕ), ∃ G : ModField (cw b) p.r → Curve, Pr (cw a) (cw b) → Reads p (cw a) (cw b) G := fun a b => by
    by_cases hb : Pr (cw a) (cw b)
    · obtain ⟨G, hG⟩ := exists_reads hp (planeGraph_of @N27_5Closed.n27_5 N28_2Proof.n28_2 hp hk) hb
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => Curve.const (pt 0), fun h => absurd h hb⟩
  choose G hG using hrd
  exact ⟨G, hG⟩

/-- **Good samples** `(a, q, h)`: they are read in all windows, and the field has partners in the plane. -/
def Good3 {ι : Type} (p : Seed) (θ : Fin 2 → ℝ) (e : Fin 2 → PlaneField → PlaneRay) (ψ : ι → zsSub ((⊤ : Opens ℂ) : Set ℂ))
    (G : ∀ _ b : Finset (ℕ × ℕ), ModField (cw b) p.r → Curve) (U : Window) (a q : Ray) (h : Fld U) : Prop :=
  ∀ a₀ b : Finset (ℕ × ℕ), Pr (cw a₀) (cw b) → insideCompactly (cw b) U → ReadIn p θ U (cw a₀) (cw b) (G a₀ b) a q h ∧
    ∀ i, ∃ g, PlaneGood p θ e (cw a₀) (cw b) (G a₀ b) (ψ i) g ∧ pfp p (cw b) g = pfp p (cw b) h

theorem ae_good3 {ι : Type} [Countable ι] {ψ : ι → zsSub ((⊤ : Opens ℂ) : Set ℂ)} {S : Fin 2 → PlaneField → Ray}
    {e : Fin 2 → PlaneField → PlaneRay} {d : ConeSample p U Ω} (hpl : Pl p d.θ S e) (hp : p.good) (hk : p.q < 4)
    (hdf : d.θ 1 - d.θ 0 ∈ Ioo 0 (p.r / p.σ)) (hU : properData U m)
    (hg : RayFamily (.proper U m) p P (fun _ => 0) d.θ d.h d.γ)
    {G : ∀ _ b : Finset (ℕ × ℕ), ModField (cw b) p.r → Curve} (hG : ∀ a b : Finset (ℕ × ℕ), Pr (cw a) (cw b) → Reads p (cw a) (cw b) (G a b)) :
    ∀ᵐ x ∂P, Good3 p d.θ e ψ G U (d.first x) (d.second x) (d.h x) := by
  unfold Good3
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  by_cases hb : Pr (cw a) (cw b) ∧ insideCompactly (cw b) U
  swap
  · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hb
  obtain ⟨-, hP, hh, hs, -⟩ := hg
  have hh' : HasLawOn P d.h (gffLaw U m) :=
    ⟨hh.1, hh.2.trans (ite_eq_right hU.2.2.2.1 : (Background.proper U m).law = gffLaw U m)⟩
  have h2 : ∀ᵐ x ∂P, ∀ i, ∃ g, PlaneGood p d.θ e (cw a) (cw b) (G a b) (ψ i) g ∧ pfp p (cw b) g = pfp p (cw b) (d.h x) :=
    ae_all_iff.2 fun i => ae_partner hp hU hh' hb.1 hb.2 (ae_planeGood hpl hp hk hdf (hG a b hb.1) (ψ i))
  filter_upwards [ae_readIn hp hk hU hs hb.1 hb.2 (hG a b hb.1), h2] with x a1 a2 _ _ using ⟨a1, a2⟩

theorem Good3.linked {ι : Type} {ψ : ι → zsSub ((⊤ : Opens ℂ) : Set ℂ)} {e : Fin 2 → PlaneField → PlaneRay}
    {G : ∀ _ b : Finset (ℕ × ℕ), ModField (cw b) p.r → Curve} (hp : p.good) (hU : properData U m) {i : ι} {a q q' : Ray} {h : Fld U}
    (H : Good3 p θ e ψ G U a q h) (H' : Good3 p θ e ψ G U a q' (h + dirFld U (ψ i) 1)) {M : Set ℂ} (hM : M ⊆ points U) (hMc : IsCompact M) :
    ∃ W, M ⊆ points W ∧ Linked p (θ 0) (θ 1) U W (tsupport (ψ i).1) a q q' := by
  have hex : Exhausts U (exhauster U) := Classical.epsilon_spec (N22_1Fin.exists_exhausts_of_proper hU)
  obtain ⟨a₀, b₀, hab, hb, hMa⟩ := N29_8Prop.exists_window hex hMc hM
  obtain ⟨H1, H2⟩ := H a₀ b₀ hab hb
  obtain ⟨g, k1, k2⟩ := H2 i
  exact ⟨cw a₀, hMa, linked_window hp hab hb H1 (H' a₀ b₀ hab hb).1 k1 k2⟩

/-- **Good samples exist.** -/
theorem exists_linked {ι : Type} [Countable ι] (ψ : ι → zsSub ((⊤ : Opens ℂ) : Set ℂ)) (d : ConeSample p U Ω) (hd : d.valid P m) :
    ∃ R : Ray → Ray → Fld U → Prop, (∀ᵐ x ∂P, R (d.first x) (d.second x) (d.h x)) ∧ ∀ i a q q' h, R a q h → R a q' (h + dirFld U (ψ i) 1) →
      ∀ M ⊆ points U, IsCompact M → ∃ W, M ⊆ points W ∧ Linked p (d.θ 0) (d.θ 1) U W (tsupport (ψ i).1) a q q' := by
  obtain ⟨hp, hk, hU, h0, h01, h1, hg⟩ := hd
  have hdf : d.θ 1 - d.θ 0 ∈ Ioo 0 (p.r / p.σ) := ⟨sub_pos.2 h01, (sub_le_self _ h0).trans_lt h1⟩
  obtain ⟨S, e, hpl⟩ := exists_plane @N27_5Closed.n27_5 N28_2Proof.n28_2 planeGraphs hp hk.2 hdf
  obtain ⟨G, hG⟩ := exists_readings hp hk.2
  exact ⟨Good3 p d.θ e ψ G U, ae_good3 hpl hp hk.2 hdf hU hg hG, fun i a q q' h H H' M hM hMc => H.linked hp hU H' hM hMc⟩

end IGBlueprint.Lib.N37_4Fin
