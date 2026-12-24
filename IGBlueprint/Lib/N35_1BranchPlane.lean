import IGBlueprint.Lib.N35_1Reverse
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1Exhaust
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.S22
import IGBlueprint.S28Graph

/-! Node 35.1: the branch of a proper domain and the flow line of the plane are one function of
the local field. The function is the one of node 28.3 in the proper domain, and the reverse
comparison of `N35_1Reverse` carries it to the plane. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

/-! ### Exits of a smaller window -/

theorem first_hit {e : PlaneRay} {V : Window} (hV : 0 ∈ points V) (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (hHit : ∃ t, e.η t ∉ points V) :
    e.η (e.exitTime V) ∉ points V ∧ ∀ u < e.exitTime V, e.η u ∈ points V := by
  obtain ⟨hT, hs⟩ := exitRay_stopped_of_hit hV hc h0 hHit
  have h1 := hs.1
  have h2 := hs.2.1
  rw [hT] at h1 h2
  refine ⟨by simpa [PlaneRay.exitRay, PlaneRay.absolute] using h1, fun u hu => ?_⟩
  simpa [PlaneRay.exitRay, PlaneRay.absolute, min_eq_right hu.le] using h2 u hu

theorem exitPath_absolute {e : PlaneRay} {V : Window} {s : ℝ}
    (hhit : e.η (e.exitTime V) ∉ points V) (hprev : ∀ u < e.exitTime V, e.η u ∈ points V)
    (hs : e.exitTime V ≤ s) : (e.absolute s).exitPath V = e.exitPath V := by
  unfold PlaneRay.exitPath
  rw [exitTime_absolute_of_first hs hhit hprev]
  unfold PlaneRay.prefixTo Curve.ofFun
  have key : ∀ u : unitInterval,
      (if (u : ℝ) ≤ 0 then pt 0 else pt ((e.absolute s).η (e.exitTime V + Real.log u)))
        = (if (u : ℝ) ≤ 0 then pt 0 else pt (e.η (e.exitTime V + Real.log u))) := by
    intro u
    split_ifs with hu
    · rfl
    have hlog : Real.log (u : ℝ) ≤ 0 := Real.log_nonpos u.2.1 u.2.2
    have : min s (e.exitTime V + Real.log u) = e.exitTime V + Real.log u :=
      min_eq_right (by linarith)
    simp only [PlaneRay.absolute, Function.comp_apply, this]
  congr 2
  funext p
  exact propext (forall_congr' fun u => by beta_reduce; rw [key u])

/-- Stopping at a larger window first does not change the exit path of a smaller one. -/
theorem exitPath_exitRay {e : PlaneRay} {V W : Window} (hV : 0 ∈ points V)
    (hVW : points V ⊆ points W) (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hHit : ∃ t, e.η t ∉ points W) : (e.exitRay W).exitPath V = e.exitPath V := by
  have hHitV : ∃ t, e.η t ∉ points V := hHit.imp fun t ht h => ht (hVW h)
  obtain ⟨hhit, hprev⟩ := first_hit hV hc h0 hHitV
  obtain ⟨hhitW, -⟩ := first_hit (hVW hV) hc h0 hHit
  refine exitPath_absolute hhit hprev ?_
  by_contra! h
  exact hhitW (hVW (hprev _ h))

theorem tendsto_absolute {e : PlaneRay} (h0 : Tendsto e.η atBot (𝓝 0)) (s : ℝ) :
    Tendsto (e.absolute s).η atBot (𝓝 0) := by
  refine h0.congr' ?_
  filter_upwards [eventually_le_atBot s] with t ht
  simp [PlaneRay.absolute, min_eq_right ht]

/-! ### A measurable reader of the exit path on codes -/

def codeExit (V : Window) (c : PlaneCode) : Curve :=
  prefixRead ((planeContinuous (decodePlane c)).exitTime V, decodePlane c)

theorem measurable_codeExit (V : Window) : Measurable (codeExit V) :=
  measurable_prefixRead.comp
    (((measurable_exitTime_version V).comp measurable_decodePlane).prodMk measurable_decodePlane)

theorem codeExit_encode (V : Window) {e : PlaneRay} (he : e ∈ PrefixRegular) :
    codeExit V (encodePlane e) = e.exitPath V := by
  have hc : e ∈ planeCont := he.1
  unfold codeExit
  rw [decodePlane_encode hc, show planeContinuous e = e from if_pos hc, prefixRead_eq he]
  rfl

/-! ### Restriction of a field mod `r` to a smaller window -/

def restrictMod (r : ℝ) {O A : Window} (hOA : O ≤ A) : ModField A r → ModField O r :=
  Quot.lift (fun g => reduceField r (restrictField O g)) (by
    rintro a b ⟨n, hn⟩
    refine Quot.sound ⟨n, ?_⟩
    rw [hn, restrict_shift hOA])

theorem measurable_restrictMod (r : ℝ) {O A : Window} (hOA : O ≤ A) :
    Measurable (restrictMod r hOA) := fun s hs => by
  have hred : Measurable (fun g : Fld O => reduceField r g) := fun _ h => h
  show MeasurableSet ((fun g : Fld A => restrictMod r hOA (reduceField r g)) ⁻¹' s)
  exact (hred.comp (measurable_restrictField hOA)) hs

theorem exhausts_of {U : Window} (hc : IsConnected (points U)) (h0 : 0 ∈ points U) :
    Exhausts U (exhauster U) :=
  Classical.epsilon_spec (exists_exhausts hc h0)

private theorem chi_two_pos : 0 < chi 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have h : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff h2.ne', hsq]
  unfold chi QuantumZipper.chiC
  rw [h]
  linarith

/-! ### One function for the two rays -/

/-- The exit path of level `n` of the branch of a proper domain, and of every turn of the
entrance ray of the plane, are one measurable function of the field mod `r` on the next window of
the exhaustion. -/
theorem branch_graph (U : Window) (m : ℂ → ℝ) (hU : properData U m) (n : ℕ) :
    ∃ G : ModField (exhauster U (n+1)) (Seed.flow 2 0 0).r → Curve, Measurable G ∧
      (∀ᵐ y ∂maximal (Seed.flow 2 0 0) U m, (y.1 n).exitPath (exhauster U n) =
        G (reduceField (Seed.flow 2 0 0).r (restrictField (exhauster U (n+1)) y.2))) ∧
      (∀ᵐ q ∂entrance (Seed.flow 2 0 0), ∀ (i : ℤ) (g : PlaneField),
        reduceField (Seed.flow 2 0 0).r g = q.2 → (liftRay q.1 i).exitPath (exhauster U n) =
          G (reduceField (Seed.flow 2 0 0).r (restrictField (exhauster U (n+1)) g))) := by
  have h283 := n28_3 2 0 0 (by norm_num [flowing]) (by linarith [chi_two_pos])
  set p := Seed.flow 2 0 0 with hpdef
  obtain ⟨hp, -, -, -, h⟩ := h283
  have hex := exhausts_of hU.2.1 hU.2.2.1
  set V := exhauster U n with hVdef
  set O := exhauster U (n+1) with hOdef
  have hV : exitWindow V U := (hex.1 n).1
  have hO : exitWindow O U := (hex.1 (n+1)).1
  have hVO : insideCompactly V O := (hex.1 n).2
  have hVOp : points V ⊆ points O := fun z hz => hVO.2 (subset_closure hz)
  have hOU : O ≤ U := fun z hz => hO.2.2.2 (subset_closure hz)
  obtain ⟨-, G, hG, hae⟩ := (h U m hU).2 V O hV hO hVO
  refine ⟨G, hG, ?_⟩
  have hn := n22_1 p U m hp hU
  obtain ⟨-, hcons, hlevel⟩ : Maximal p U m (exhauster U) (maximal p U m) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  have hpres : ∀ k, ExitPrescription p m (exhauster U k) (exitJoint p m (exhauster U k) U) :=
    fun k => Classical.epsilon_spec (hn.1 _ (hex.1 k).1).1.exists
  have hmaxn : ∀ᵐ y ∂maximal p U m,
      G (reduceField p.r (restrictField O y.2)) = (y.1 n).exitPath V := by
    rw [← (hlevel n).2] at hae
    exact ae_of_ae_map (hlevel n).1 hae
  refine ⟨hmaxn.mono fun y hy => hy.symm, ?_⟩
  have hreg : ∀ᵐ x ∂exitJoint p m O U,
      x.1.stoppedAt O ∧ x.1 ∈ planeCont ∧ Tendsto x.1.η atBot (𝓝 0) := by
    filter_upwards [(hpres (n+1)).2.1, exit_continuous (hpres (n+1))] with x hx hc
    exact ⟨hx.1, hc, hx.2.1.1.1⟩
  have hreg' : ∀ᵐ y ∂maximal p U m, (y.1 (n+1)).stoppedAt O ∧ y.1 (n+1) ∈ planeCont ∧
      Tendsto (y.1 (n+1)).η atBot (𝓝 0) := by
    rw [show exitJoint p m O U = (maximal p U m).map (fun x => (x.1 (n+1), x.2)) from
      (hlevel (n+1)).2.symm] at hreg
    exact ae_of_ae_map (hlevel (n+1)).1 hreg
  have hred : Measurable (fun g : Fld O => reduceField p.r g) := fun _ h => h
  have hSm : MeasurableSet {x : ExitPair U |
      codeExit V (encodePlane x.1) = G (reduceField p.r (restrictField O x.2))} :=
    measurableSet_eq_fun ((measurable_codeExit V).comp (measurable_encodePlane.comp measurable_fst))
      (hG.comp (hred.comp ((measurable_restrictField hOU).comp measurable_snd)))
  have hJ : ∀ᵐ x ∂exitJoint p m O U,
      codeExit V (encodePlane x.1) = G (reduceField p.r (restrictField O x.2)) := by
    rw [show exitJoint p m O U = (maximal p U m).map (fun x => (x.1 (n+1), x.2)) from
      (hlevel (n+1)).2.symm]
    refine (ae_map_iff (hlevel (n+1)).1 hSm).2 ?_
    filter_upwards [hcons, hmaxn, hreg'] with y hc hy hr
    obtain ⟨hst, hpc, h0⟩ := hr
    have hhit : ∃ t, (y.1 (n+1)).η t ∉ points V := ⟨_, fun h => hst.1 (hVOp h)⟩
    change codeExit V (encodePlane (y.1 (n+1))) = G (reduceField p.r (restrictField O y.2))
    rw [hy, codeExit_encode V (prefixRegular_of_cont hpc h0), ← (hc n).2,
      exitPath_exitRay hV.1 subset_rfl hpc.1.2 h0 hhit]
  obtain ⟨A, hAU, hKA, hM⟩ := plane_of_disk p hp U O m hU hO (hpres (n+1))
  have hOA : O ≤ A := fun z hz => hKA (subset_closure hz)
  have hMm : MeasurableSet {c : PlaneCode × ModField A p.r |
      codeExit V c.1 = G (restrictMod p.r hOA c.2)} :=
    measurableSet_eq_fun ((measurable_codeExit V).comp measurable_fst)
      (hG.comp ((measurable_restrictMod p.r hOA).comp measurable_snd))
  have hres : ∀ (W : Window), A ≤ W → O ≤ W → ∀ g : Fld W,
      restrictMod p.r hOA (reduceField p.r (restrictDist A g))
        = reduceField p.r (restrictField O g) := by
    intro W hAW hOW g
    change reduceField p.r (restrictField O (restrictDist A g))
      = reduceField p.r (restrictField O g)
    rw [restrictField_eq hOA, N25_2.restrictDist_restrictDist hOA hAW, ← restrictField_eq hOW]
  have hplane := hM _ hMm (by
    filter_upwards [hJ] with x hx
    change codeExit V (encodePlane x.1)
      = G (restrictMod p.r hOA (reduceField p.r (restrictDist A x.2)))
    rw [hres U hAU hOU]
    exact hx)
  have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
    (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
  filter_upwards [hplane, hgen, entrance_planeCont p hp] with q hq hg hqc i g hgq
  have h1 : codeExit V (encodePlane ((liftRay q.1 i).exitRay O))
      = G (restrictMod p.r hOA (reduceField p.r (restrictDist A g))) := hq i g hgq
  rw [hres ⊤ le_top le_top] at h1
  have hec : liftRay q.1 i ∈ planeCont := liftRay_cont hqc i
  have h0 : Tendsto (liftRay q.1 i).η atBot (𝓝 0) := (hg 0).1
  have hbd : Bornology.IsBounded (points O) := hO.2.2.1.isBounded.subset subset_closure
  have hhit0 : ∃ t, q.1.η t ∉ points O := generated_has_exit hg hO.1 hbd
  have hhit : ∃ t, (liftRay q.1 i).η t ∉ points O := hhit0
  have hreg1 : (liftRay q.1 i).exitRay O ∈ PrefixRegular :=
    prefixRegular_of_cont (N27_5.exitRay_mem_planeCont hec O) (tendsto_absolute h0 _)
  rwa [codeExit_encode V hreg1, exitPath_exitRay hV.1 hVOp hec.1.2 h0 hhit] at h1

/-! ### The branch of a tree sample -/

/-- The branch from `w i` in a proper domain, seen from `w i`: its level `n` exit path is the
function of `branch_graph` of the field moved to `w i`, and the plane has the same function. -/
theorem branch_sample {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ}
    {θ : ℝ} {z w : ℕ → ℂ} (T : TreeSample U Ω) (hv : T.valid P m 2 θ z w) (i n : ℕ) :
    ∃ G : ModField (exhauster (around U (w i)) (n+1)) (Seed.flow 2 0 0).r → Curve,
      Measurable G ∧
      (∀ᵐ x ∂P, (T.extra x i n).exitPath (exhauster (around U (w i)) n) =
        G (reduceField (Seed.flow 2 0 0).r (restrictField (exhauster (around U (w i)) (n+1))
          (moveField (around U (w i)) (w i) (θ * (Seed.flow 2 0 0).σ) (T.field x))))) ∧
      (∀ᵐ q ∂entrance (Seed.flow 2 0 0), ∀ (j : ℤ) (g : PlaneField),
        reduceField (Seed.flow 2 0 0).r g = q.2 →
          (liftRay q.1 j).exitPath (exhauster (around U (w i)) n) =
            G (reduceField (Seed.flow 2 0 0).r
              (restrictField (exhauster (around U (w i)) (n+1)) g))) := by
  obtain ⟨hmean, -, -, hsame⟩ := hv
  obtain ⟨hGr, htop, hcon, hharm⟩ := hmean
  have hray := hsame.2.2.2.2 i
  have hz : w i ∈ points U := hray.1
  have hb : (Background.proper U m).valid := Or.inl ⟨hGr, htop, hharm, rfl⟩
  have hpd := N25_1.properData_around hb hcon htop hz (θ * (Seed.flow 2 0 0).σ)
  have hlaw := hray.2.2
  dsimp only at hlaw
  rw [ite_eq_right (show (Background.proper U m).U ≠ ⊤ from htop)] at hlaw
  obtain ⟨G, hG, hmax, hplane⟩ := branch_graph _ _ hpd n
  refine ⟨G, hG, ?_, hplane⟩
  rw [show maximal (Seed.flow 2 0 0) (around (Background.proper U m).U (w i))
      (fun u => (Background.proper U m).m (u + w i) + θ * (Seed.flow 2 0 0).σ)
    = P.map (fun x => (T.extra x i, moveField (around U (w i)) (w i)
        (θ * (Seed.flow 2 0 0).σ) (T.field x))) from hlaw.2.symm] at hmax
  exact ae_of_ae_map hlaw.1 hmax

end IGBlueprint.Lib.N35_1
