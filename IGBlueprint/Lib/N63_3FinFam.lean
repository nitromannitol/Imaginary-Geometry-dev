import IGBlueprint.Lib.N63_1FinCvh

/-!
# Node 63.3: curves of the lens field in the plane

`Fam K φ Gf Gp`: a curve `Gf G` and a chart `Gp G` for each field `G` of the half-plane, such that `Gf G` follows the curves of `G` with the angle `φ`. `fam_fix`:
in a fixed disk of the plane it follows the curves of the plane field. `fam_cel`, `fam_lens`: the same in each scaled disk at the walls of a point.
(The proofs are those of `len_fix`, `cel_cvd` and `lens_cvd` of 63.1.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis pullW)
open IGBlueprint.Lib.N36_2Fin (Fit Two dsa rwa' lawR prj inR)
open IGBlueprint.Lib.N28_4Fin (plaw sd good isProb_plaw)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_3 Open34_4)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N63_1Fin (Cvd null_cvd dual_flow cel_aem subarc_of_prefix)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {K φ : ℝ} {Gf : HField → Curve} {Gp : HField → SphereMap}

/-- The chart is good and the curve lies in the closed half-plane. -/
def Nic (c : Curve) (Ψ : SphereMap) : Prop := c.trace ⊆ closure half ∧ ContinuousOn Ψ (closure half) ∧ MapsTo Ψ (closure half) (closure half)

/-- A curve and a chart for each field, which follow the curves of the field. -/
structure Fam (K φ : ℝ) (Gf : HField → Curve) (Gp : HField → SphereMap) : Prop where
  run : AEMeasurable Gf (plainHeights K).law
  str : ∀ u v : ℚ, (0 : ℝ) < u → (u : ℝ) < v → (v : ℝ) < 1 → AEMeasurable (fun G => ((Gf G).part u v).map (Gp G)) (plainHeights K).law
  nic : ∀ᵐ G ∂(plainHeights K).law, Nic (Gf G) (Gp G)
  cov : ∀ {ι : Type} [Countable ι] {q : ℕ → ℂ} {w : ι → Window × Window}, denseList hWin q → Basis (points hWin) w →
    ∀ᵐ G ∂(plainHeights K).law, Cvd (Gf G) (Gp G) (cds (dual K) φ q w G)

/-- **In a fixed disk.** -/
theorem fam_fix (hK : narrow K) (Fm : Fam K φ Gf Gp) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (hc : ContinuousOn (l.chartAt z) (closure half))
    {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList ⊤ q) {w : ι → Window × Window} (hw : Basis (univ : Set ℂ) w) :
    ∀ᵐ G ∂(plainHeights K).law, ∀ h : PlaneField, G = l.unsigned (dual K) z h →
      Cvd (Gf G) (l.chartAt z ∘ Gp G) (cds (dual K) φ q w h) := by
  have hk := dual_flow hK
  obtain ⟨V, -, C⟩ := N36_2Fin.lens_conf hv hi z
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hne : (points V).Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq (le_top : V ≤ ⊤) hne
  have hB := C.pull_basis hw (subset_univ _)
  have f1 := N43_1Fin.ae_chart hk (N47_2Fin.Pie.planeVersion hk) C hHG hHt hHc le_rfl (N36_2Fin.plain_hrm K) φ hw (subset_univ _) (q := q) (e := en)
  have hbl : gffLaw hWin (plainHeights K).mean = (plainHeights K).law := rfl
  rw [hbl] at f1
  have f2 := Fm.cov (C.pull_dense hq le_top hen) hB
  filter_upwards [f1, f2, Fm.nic] with G g1 g2 g3 h hG
  have hch := g1 ⊤ h le_top fun O hO1 hO2 => by
    rw [hG, N36_2Fin.uns_eq hk.1 hv hi h]
    exact N27_5FinHR.restrict_pull (subset_closure.trans hO2) C.fd C.bij.injOn (fun _ _ => mem_univ _) (continuousOn_const.mul C.acont) _
  have hmem : ∀ i : N47_2Fin.Pie.Ix (fun n => Function.invFunOn (prj l z) (points hWin) (q (en n))) (pullW (Function.invFunOn (prj l z) (points hWin)) w (points V)),
      q (en i.1.1) ∈ points (w i.1.2.1).1 := fun i => by
    have h4 := i.2
    have s1 : points (w i.1.2.1).1 ⊆ points V := (subset_closure.trans (hw.pair _).ins.2).trans (subset_closure.trans i.1.2.2)
    have h4' : Function.invFunOn (prj l z) (points hWin) (q (en i.1.1)) ∈ points (N43_1Fin.imW (Function.invFunOn (prj l z) (points hWin)) (w i.1.2.1).1) := h4
    rw [C.homeo.symm.points_imW s1] at h4'
    obtain ⟨v, hv, h5⟩ := h4'
    rwa [← C.gi (s1 hv) (hen.mem _) h5]
  have htr : ∀ i, (cds (dual K) φ (fun n => Function.invFunOn (prj l z) (points hWin) (q (en n)))
      (pullW (Function.invFunOn (prj l z) (points hWin)) w (points V)) G i).trace ⊆ half := fun i =>
    (hch.tr i.1.1 i.1.2 (hmem i)).trans (image_mono (hB.pair i.1.2).sub)
  refine (Cvd.push g2 g3.1 g3.2.1 g3.2.2 hc fun i => (htr i).trans subset_closure).pre fun i =>
    ⟨⟨(en i.1.1, i.1.2.1), hmem i⟩, ?_⟩
  have e1 : (cds (dual K) φ (fun n => Function.invFunOn (prj l z) (points hWin) (q (en n)))
      (pullW (Function.invFunOn (prj l z) (points hWin)) w (points V)) G i).map (l.chartAt z) = cds (dual K) φ q w h ⟨(en i.1.1, i.1.2.1), hmem i⟩ := by
    refine Eq.trans (N17_2Chart.map_congr (htr i) ?_) (hch.eq i.1.1 i.1.2 (hmem i))
    rintro _ ⟨ζ, hζ, rfl⟩
    exact N34_5FinPrj.chartAt_pt hv z hζ
  rw [e1]
  exact subarc_of_prefix ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩

variable {z w₀ : ℂ} {L R : PlaneField → Ray} {ι : Type} {q : ℕ → ℂ} {w : ι → Window × Window}

/-- **In the disk of a label.** -/
theorem fam_cel (h3 : Open34_3) (h4 : Open34_4) (hK : narrow K) (Fm : Fam K φ Gf Gp) [Countable ι] (hq : denseList ⊤ q) (hw : Basis (univ : Set ℂ) w)
    {Q : ℕ → ℂ} {u₀ : ℂ} (hQ : Sites Q u₀) {L R : ℕ → PlaneField → Ray} (T : ∀ i, Two (dual K) (Q i) (L i) (R i)) (i : ℕ) (w₀ : ℂ) :
    ∀ᵐ h ∂plaw (sd (dual K)), h ∈ inR (dual K) (Q i) w₀ →
      Cvd (Gf (rwa' (dual K) (Q i) w₀ (L i) (R i) h)) ((dsa (dual K) (Q i) w₀ (L i h) (R i h)).chartAt (Q i) ∘ Gp (rwa' (dual K) (Q i) w₀ (L i) (R i) h))
        (cds (dual K) φ q w (wallSection (dual K) (L i) id h)) := by
  have hk := dual_flow hK
  set k := dual K with hkd
  have hdd : dual k = K := N36_2Fin.dd hK.1
  have hP := isProb_plaw (good hk)
  have hE := N36_2Fin.inR_null hk (T i) w₀
  have C := N36_2Fin.cel_of h3 h4 hk (T i) w₀
  have hp := N34_5FinDsk.prob_plain k
  have : IsFiniteMeasure (lawR k (Q i) w₀) := by unfold lawR; infer_instance
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : Nonempty PlaneField := ⟨0⟩
  rw [← ae_restrict_iff'₀ hE]
  show ∀ᵐ h ∂lawR k (Q i) w₀, _
  have G : ∀ᵐ h ∂lawR k (Q i) w₀, Geo k Q (L · h) (R · h) (ctr k h) ∧ h ∈ inR k (Q i) w₀ :=
    (ae_restrict_of_ae (N36_2Fin.geo_ae h3 h4 hk hQ T)).and (ae_restrict_mem₀ hE)
  have F : ∀ᵐ h ∂lawR k (Q i) w₀, Fit k (L i h) (R i h) (dsa k (Q i) w₀ (L i h) (R i h)) ∧
      InjOn (dsa k (Q i) w₀ (L i h) (R i h)).project H ∧ ContinuousOn ((dsa k (Q i) w₀ (L i h) (R i h)).chartAt (Q i)) (closure half) :=
    G.mono fun h hh => ⟨(N36_2Fin.disk_ex hh.1 hh.2).1, (N36_2Fin.prj_bij hh.1 (N36_2Fin.disk_ex hh.1 hh.2).1).injOn,
      N36_2Fin.disk_cont hh.1 (N36_2Fin.disk_ex hh.1 hh.2).1⟩
  have hgp : ∀ᵐ h ∂lawR k (Q i) w₀, Nic (Gf (rwa' k (Q i) w₀ (L i) (R i) h)) (Gp (rwa' k (Q i) w₀ (L i) (R i) h)) :=
    C.ae hk (Φ := fun G => Nic (Gf G) (Gp G)) (by rw [hdd]; exact Fm.nic)
  -- the event is measurable
  have hN : NullMeasurableSet {h | Cvd (Gf (rwa' k (Q i) w₀ (L i) (R i) h)) ((dsa k (Q i) w₀ (L i h) (R i h)).chartAt (Q i) ∘ Gp (rwa' k (Q i) w₀ (L i) (R i) h))
        (cds k φ q w (wallSection k (L i) id h))} (lawR k (Q i) w₀) := by
    refine null_cvd ?_ (fun u v h1 h2 h3 => ?_) fun j => ?_
    · exact cel_aem hk C (by rw [hdd]; exact Fm.run)
    · have h5 : AEMeasurable (fun G : HField => ((Gf G).part u v).map (Gp G)) (plainHeights (dual k)).law := by
        rw [hdd]; exact Fm.str u v h1 h2 h3
      have h6 := C.ae hk h5.ae_eq_mk
      have hcp : IsCompact (closure half) := isClosed_closure.isCompact
      have h7 : ∀ᵐ h ∂lawR k (Q i) w₀, ((Gf (rwa' k (Q i) w₀ (L i) (R i) h)).part u v).trace ⊆ closure half := hgp.mono fun h hh =>
        (N17_3Fin.part_sub _ ⟨h1.le, (h2.trans h3).le⟩ ⟨(h1.trans h2).le, h3.le⟩ h2.le).trans hh.1
      have h8 : ∀ᵐ h ∂lawR k (Q i) w₀, ((h5.mk _) (rwa' k (Q i) w₀ (L i) (R i) h)).trace ⊆ closure half := by
        filter_upwards [h6, hgp, h7] with h a1 a2 a3
        rw [← a1, N6_4Fin.trace_map_on hcp a3 a2.2.1]
        rintro _ ⟨x, hx, rfl⟩
        exact a2.2.2 (a3 hx)
      refine (C.curve (F.mono fun h hh => hh.2.2) h5.measurable_mk h8).congr ?_
      filter_upwards [h6, hgp, F, h7] with h a1 a2 a3 a4
      rw [← a1]
      exact N17_2Chart.map_map hcp hcp a4 a2.2.1 a2.2.2 a3.2.2
    · have h5 := N47_2Fin.Pie.measurable_cds (θ := φ) hk (N47_2Fin.Pie.planeVersion hk) (U := ⊤) hw j
      refine h5.aemeasurable.congr (ae_of_all _ fun h => ?_)
      exact N36_2Fin.codeO_congr (N29_12Fin.fc_restrict le_top (N36_2Fin.field_congr k (L i) h))
  have key := N36_2Fin.hold C.given (fun Q => N26_1Fin.stdAe_std Q) (enc := N36_2Fin.enc)
        N36_2Fin.meas_enc (dec := N36_2Fin.dcd)
        (G.mono fun h hh => N36_2Fin.dcd_enc (N36_2Fin.walls_codd hh.1 i))
        (Good := fun h g => ∀ h' : PlaneField, g = (dsa k (Q i) w₀ (L i h) (R i h)).unsigned k (Q i) h' →
          Cvd (Gf g) ((dsa k (Q i) w₀ (L i h) (R i h)).chartAt (Q i) ∘ Gp g) (cds k φ q w h'))
        (C := fun h => Fit k (L i h) (R i h) (dsa k (Q i) w₀ (L i h) (R i h)) ∧
          InjOn (dsa k (Q i) w₀ (L i h) (R i h)).project H ∧ ContinuousOn ((dsa k (Q i) w₀ (L i h) (R i h)).chartAt (Q i)) (closure half))
        (ae_of_all _ fun h hh => by rw [hdd]; exact fam_fix hK Fm (N36_2Fin.fit_valid hh.1) hh.2.1 (Q i) hh.2.2 hq hw) hN
        (ae_of_all _ fun y' h' hZ hG => ?_)
  · filter_upwards [F, key] with h h1 h2 using h2 h1
  · have e : dsa k (Q i) w₀ (L i h') (R i h') = dsa k (Q i) w₀ (L i y') (R i y') := by unfold dsa; rw [hZ]
    rw [e] at hG
    exact hG _ rfl

theorem plain_neg (K : ℝ) : (Word.bare.field K).map (fun g : HField => -g) = (plainHeights K).law := by
  rw [show Word.bare.field K = _ from (N36_2Fin.Fie.law_neg K).symm, Measure.map_map N7_1F.measurable_neg_fld N7_1F.measurable_neg_fld,
    show ((fun g : HField => -g) ∘ fun T : HField => -T) = id from funext fun g => neg_neg g, Measure.map_id]

/-- **In each scaled disk at the walls of a point.** -/
theorem fam_lens (h3 : Open34_3) (h4 : Open34_4) (hK : narrow K) (Fm : Fam K φ Gf Gp) [Countable ι] (hq : denseList ⊤ q) (hw : Basis (univ : Set ℂ) w)
    (T : Two (dual K) z L R) : ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L h) (R h) l →
      Cvd (Gf (l.unsigned (dual K) z (wallSection (dual K) L id h))) (l.chartAt z ∘ Gp (l.unsigned (dual K) z (wallSection (dual K) L id h)))
        (cds (dual K) φ q w (wallSection (dual K) L id h)) := by
  have hk := dual_flow hK
  obtain ⟨Q, L', R', i, S, T', rfl, rfl, rfl⟩ := N36_2Fin.exists_list hk T
  have hgp : ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L' i h) (R' i h) l →
      Nic (Gf (l.unsigned (dual K) (Q i) (wallSection (dual K) (L' i) id h))) (Gp (l.unsigned (dual K) (Q i) (wallSection (dual K) (L' i) id h))) := by
    have h1 : ∀ᵐ g ∂Word.bare.field K, Nic (Gf (-g)) (Gp (-g)) := by
      have h2 := Fm.nic
      rw [← plain_neg K] at h2
      exact ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable h2
    refine (N36_2Fin.ae_fit h3 h4 hK.1 (T' i) h1).mono fun h hh l hl => ?_
    have h3 := hh l hl
    unfold N36_2Fin.fld at h3
    rwa [neg_neg] at h3
  filter_upwards [ae_all_iff.2 fun n => fam_cel h3 h4 hK Fm hq hw S T' i (TopologicalSpace.denseSeq ℂ n), N36_2Fin.geo_ae h3 h4 hk S T', hgp] with h g1 G g2 l hl
  obtain ⟨n, hn, hw'⟩ := N36_2Fin.exists_dsa (i := i) (L := (L' · h)) (R := (R' · h)) G hl
  have hd := (N36_2Fin.disk_ex (i := i) (L := (L' · h)) (R := (R' · h)) G hn).1
  have e1 := N36_2Fin.uns_same (i := i) (L := (L' · h)) (R := (R' · h)) hk G hl hd hw' (wallSection (dual K) (L' i) id h)
  obtain ⟨-, e2, -⟩ := N36_2Fin.lens_same (i := i) (L := (L' · h)) (R := (R' · h)) G hl hd hw'
  have h5 := g1 n hn
  have e3 : rwa' (dual K) (Q i) (TopologicalSpace.denseSeq ℂ n) (L' i) (R' i) h = l.unsigned (dual K) (Q i) (wallSection (dual K) (L' i) id h) := e1.symm
  rw [e3] at h5
  exact h5.congr (g2 l hl).1 fun x hx => (e2 ((g2 l hl).2.2 hx)).symm

/-- **In a clean host**, for the field of the upper disk. -/
theorem fam_host (I : N50_2Fin.Inp) (hK : narrow K) {s : Side} (Fm : Fam K s.opp.θ Gf Gp) {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}
    (hR : N50_2Fin.Rays K z L R) : N50_2Fin.Cln K z L R fun d => Cvd (Gf (-d.g)) (d.C.chartAt d.z ∘ Gp (-d.g)) fun i => d.b.arm i s := by
  have hk := dual_flow hK
  have hw := N43_1Fin.ratW_basis (univ : Set ℂ)
  have hq : denseList ⊤ z := ⟨subset_univ _, fun v _ => hR.dense v⟩
  have hcode : ∀ᵐ h ∂plaw (sd (dual K)), ∀ m l, z m ∈ points (N43_1Fin.ratW (univ : Set ℂ) l).1 → ∀ e : Side, ∀ h', fieldCongr (sd (dual K)).r h h' →
      (N43_1Fin.codeO (sd (dual K)) (z m) (N36_2Fin.ang e * (sd (dual K)).σ) (N43_1Fin.ratW (univ : Set ℂ) l).1 (N43_1Fin.ratW (univ : Set ℂ) l).2
        (restrictField (N43_1Fin.ratW (univ : Set ℂ) l).2 h')).Prefix (planeBranch (z m) (e.select (L m h) (R m h))) := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun l => ?_
    by_cases hm : z m ∈ points (N43_1Fin.ratW (univ : Set ℂ) l).1
    · refine (N36_2Fin.code_branch hk (A := fun e h => e.select (L m h) (R m h)) (fun e => ?_) (hw.pair l) hm).mono fun h hh _ => hh
      cases e with
      | left => exact (hR.two m).1
      | right => exact (hR.two m).2
    · exact ae_of_all _ fun h h1 => absurd h1 hm
  filter_upwards [hcode, ae_all_iff.2 fun i => fam_lens I.h343 I.h344 hK Fm hq hw (hR.two i)] with h hcd hln i j hc
  have h1 := hln i _ ⟨hc.2.1, hc.2.2.1⟩
  have e : (N50_2Fin.hst K z L R h i j).C.unsigned (dual K) (z i) (wallSection (dual K) (L i) id h) = -(N50_2Fin.hst K z L R h i j).g := (neg_neg _).symm
  rw [e] at h1
  refine Cvd.pre (R := cds (dual K) s.opp.θ z (N43_1Fin.ratW (univ : Set ℂ)) (wallSection (dual K) (L i) id h)) ?_ fun p => ⟨p.1.1, ?_⟩
  · exact h1
  · have h2 := hcd p.1.1 p.1.2 p.2 s.opp _ (N36_2Fin.field_congr (dual K) (L i) h)
    refine subarc_of_prefix ?_
    have e2 : s.opp.θ = N36_2Fin.ang s.opp := by cases s <;> simp [Side.θ, N36_2Fin.ang, Side.select, Side.sign, Side.opp]
    have e3 : (s.opp.select (L p.1.1 h) (R p.1.1 h)) = (N50_2Fin.hst K z L R h i j).b.ray p.1.1 s := by cases s <;> rfl
    show Curve.Prefix (N43_1Fin.codeO (sd (dual K)) _ (s.opp.θ * _) _ _ _) _
    rw [e2]
    rw [e3] at h2
    exact h2

end IGBlueprint.Lib.N63_3Fin
