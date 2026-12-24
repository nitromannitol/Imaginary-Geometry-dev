import IGBlueprint.Lib.N69_2FinBnkMes
import IGBlueprint.Lib.N65_3FinCvg
import IGBlueprint.Lib.N69_2FinFld

/-!
# Node 69.2, `BankStep`: the walks of the copies follow the curves of the outward field

**`low_cvd`**: the chart `toO a i` carries the interior stretches of the walks of the copy `i` to stretches of the curves (`cds`) of the outward field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_3Fin (toO toO_cont toO_maps)
open IGBlueprint.Lib.N63_1Fin (Cvd null_cvd)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N43_1Fin (Basis ratW ae_chart ChartOk half_greenian)
open IGBlueprint.Lib.N59_1Fin (ev)
open IGBlueprint.Lib.N59_2Fin (hf)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {a : Arrival} {i : ℕ}

/-- The outward chart in coordinates. -/
theorem toO_pt (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) {z : ℂ} (h : z ∈ H) :
    toO a i (pt z) = pt ((hf a.stem ∘ localCoord (Rm a i)) z) ∧ localCoord (toO a i) z = (hf a.stem ∘ localCoord (Rm a i)) z := by
  have e : toO a i (pt z) = pt ((hf a.stem ∘ localCoord (Rm a i)) z) := by
    show a.stem.hydroChart (Rm a i (pt z)) = _
    rw [((Rm_mob hg).at h).1, N59_2Fin.hydroChart_pt hz.hy (le_of_lt ((Rm_mob hg).at h).2)]; rfl
  exact ⟨e, by show value (toO a i (pt z)) = _; rw [e]; rfl⟩

theorem toO_conf (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) : N42_1Fin.Conf (hf a.stem ∘ localCoord (Rm a i)) :=
  Conf_comp (hf_conf hz) (mob_conf (Rm_mob hg))

theorem cpy_out_same {a a' : Arrival} (h : SameRecord.sameSetting a a') (i : ℕ) : toO a (cpyN a i) = toO a' (cpyN a' i) := by
  unfold toO
  rw [show cpyN a i = cpyN a' i by unfold cpyN; rw [SameRecord.index_eq h], show a.stem = a'.stem from SameRecord.stem_eq h, Rm_same h]

/-- The walk is measurable. -/
theorem low_walk (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (i : ℕ) (s : Side) :
    AEMeasurable (fun g => wlkV K (low K w u g) (cpyN (low K w u g) i) s) ((w.field K).restrict (Reg K w u)) ∧
      ∀ᵐ g ∂(w.field K).restrict (Reg K w u), (wlkV K (low K w u g) (cpyN (low K w u g) i) s).trace ⊆ closure half := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨h1, h2, κ, h3⟩ := low_rdm (w := w) hK hu i
  have hk := N47_2Fin.dual_flowing hK.1
  have hG : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), (stp (low K w u g) (cpyN (low K w u g) i)).permits (dual K) [ev s] := h2.mono fun g h =>
    N47_2Fin.permits_mono (stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) h.slit (min_le_right _ _) (gap_ne h.slit.mid) (low_window hK hw g)) (N47_2Fin.side_sub s)
  refine ⟨h3.walk hk (N47_2Fin.side_valid s) hG, ?_⟩
  filter_upwards [h3.path hk (N47_2Fin.side_valid s) hG] with g hg using (hg.st _).tame.sub

/-- **The walks of the copies follow the curves of the outward field.** -/
theorem low_cvd (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q)
    {ws : ι → Window × Window} (hws : Basis (points hWin) ws) : ∀ᵐ g ∂w.field K, (low K w u g).regularHit → ∀ i ≤ (low K w u g).index.natAbs, ∀ s : Side,
      Cvd (wlkV K (low K w u g) i s) (toO (low K w u g) i) (cds (dual K) s.θ q ws (centeredOut (dual K) g)) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hk := N47_2Fin.dual_flowing hK.1
  have key : ∀ (i : ℕ) (s : Side), ∀ᵐ g ∂w.field K, g ∈ Reg K w u →
      Cvd (wlkV K (low K w u g) (cpyN (low K w u g) i) s) (toO (low K w u g) (cpyN (low K w u g) i)) (cds (dual K) s.θ q ws (centeredOut (dual K) g)) := fun i s => by
    obtain ⟨h1, h2, κ, h3⟩ := low_rdm (w := w) hK hu i
    obtain ⟨m1, m2⟩ := low_walk (w := w) hK hw hu i s
    refine (ae_restrict_iff'₀ h1).1 ?_
    set P := (w.field K).restrict (Reg K w u) with hP
    have hN : NullMeasurableSet {g | Cvd (wlkV K (low K w u g) (cpyN (low K w u g) i) s) (toO (low K w u g) (cpyN (low K w u g) i))
        (cds (dual K) s.θ q ws (centeredOut (dual K) g))} P := by
      refine null_cvd m1 (fun x y h4 h5 h6 => ?_) fun j =>
        ((N47_2Fin.Pie.measurable_cds (θ := s.θ) hk (N47_2Fin.Pie.planeVersion hk) hws j).comp (N56_9Fin.meas_out (dual K))).aemeasurable
      exact N65_3Fin.piece_aem m1 (h2.mono fun g e => toO_cont e.slit (gap_ne e.slit.mid)) (fun p hp => out_meas hK hu i hp) m2 h4.le h5.le h6.le
    have h5 := N36_2Fin.of_cond h3.given hN (C := fun _ => True) (by
      have hG : ∀ᵐ g ∂P, (stp (low K w u g) (cpyN (low K w u g) i)).permits (dual K) [ev s] := h2.mono fun g h =>
        N47_2Fin.permits_mono (stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) h.slit (min_le_right _ _) (gap_ne h.slit.mid) (low_window hK hw g)) (N47_2Fin.side_sub s)
      filter_upwards [h3.valid, h3.same, h3.law, hG, h2, N62_5Fin.const_ae h3.given] with g₀ a1 a2 a3 a4 a5 a6 _
      set a₀ := low K w u g₀
      set n := cpyN a₀ i with hn
      have hg0 := gap_ne (i := n) a5.slit.mid
      have hz := a5.slit
      set F := hf a₀.stem ∘ localCoord (Rm a₀ n) with hF
      have cF := toO_conf (i := n) hz hg0
      have hL := slit_arg (i := n) hz hg0
      set f := toO a₀ n with hf0
      have eF : EqOn (localCoord f) F H := fun z hz' => (toO_pt hz hg0 hz').2
      have fd : DifferentiableOn ℂ (localCoord f) (points hWin) := cF.hol.congr eF
      have fi : InjOn (localCoord f) (points hWin) := cF.inj.congr eF.symm
      have fa : ∀ z ∈ points hWin, ArgOf (a₀.stem.hydroArg (localCoord (Rm a₀ n) z) + alp a₀ n z) (deriv (localCoord f) z) := fun z hz' => by
        have e1 : localCoord f =ᶠ[𝓝 z] F := by
          filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz'] with y hy using eF hy
        rw [e1.deriv_eq]; exact hL.2 z hz'
      obtain ⟨hV', C⟩ := N43_1Fin.conf_of N43_1Fin.half_sc fd fi hL.1 fa
      set V := N43_1Fin.imW (localCoord f) hWin with hVd
      have hV : V ≤ hWin := by
        show points V ⊆ points hWin
        rw [hV']; rintro _ ⟨z, hz', rfl⟩; rw [eF hz']; exact cF.maps hz'
      obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
      have hne : (points V).Nonempty := by
        obtain ⟨x, hx⟩ := hHG.1
        exact ⟨_, C.bij.mapsTo hx⟩
      obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq hV hne
      have hHm : Harmonic (points hWin) (stp a₀ n).mean := (N25_6Fin.mean_spec a1).1
      have f1 : ∀ᵐ ω ∂(stp a₀ n).law, _ := ae_chart hk (N47_2Fin.Pie.planeVersion hk) C hHG hHt hHc le_rfl hHm s.θ hws hV (q := q) (e := en)
      have f2 := wk_cvd hk a1 s a4 (C.pull_dense hq hV hen) (C.pull_basis hws hV)
      have f3 := N42_1Fin.ae_path hk a1 (N47_2Fin.side_valid s) a4
      rw [← a3.2] at f1 f2 f3
      filter_upwards [a2, a6, ae_of_ae_map a3.1 f1, ae_of_ae_map a3.1 f2, ae_of_ae_map a3.1 f3] with g b1 b2 b3 b4 b5
      have hs : SameRecord.sameSetting (low K w u g) a₀ := ⟨rfl, rfl, rfl, b2⟩
      have b1 : stp (low K w u g) (cpyN (low K w u g) i) = stp a₀ n := b1
      have hc : cpyN (low K w u g) i = n := by rw [hn]; unfold cpyN; rw [SameRecord.index_eq hs]
      show Cvd (N47_2Fin.Wal.wk (dual K) (stp (low K w u g) (cpyN (low K w u g) i)) s (ofV (low K w u g) (cpyN (low K w u g) i)))
        (toO (low K w u g) (cpyN (low K w u g) i)) _
      rw [cpy_out_same hs, b1]
      have hst : (low K w u g).stem = a₀.stem := SameRecord.stem_eq hs
      have hRm : Rm (low K w u g) (cpyN (low K w u g) i) = Rm a₀ n := by rw [hc]; exact Rm_same hs
      have halp : alp (low K w u g) (cpyN (low K w u g) i) = alp a₀ n := by rw [hc]; exact alp_same hs
      have hz2 : N62_7Fin.Slit (low K w u g).stem (low K w u g).z (low K w u g).x (low K w u g).port (low K w u g).seam := by
        have e1 : (low K w u g).x = a₀.x := by unfold Arrival.x; rw [hst]
        have e2 : (low K w u g).port = a₀.port := funext (SameRecord.port_eq hs)
        rw [hst, e1, e2, SameRecord.seam_eq hs]; exact hz
      have hfld := out_plain (i := cpyN (low K w u g) i) hz2 (gap_ne hz2.mid)
      have hch : ChartOk (dual K) (s.θ * (Seed.flow (dual K) 0 0).σ) hWin V (localCoord f) _ q en ws (ofV (low K w u g) (cpyN (low K w u g) i)) (centeredOut (dual K) g) :=
        b3 hWin (centeredOut (dual K) g) hV fun O hO1 hO2 => by
          have e3 : ofV (low K w u g) (cpyN (low K w u g) i) = pullAdd hWin (localCoord f)
              (fun z => -chi (dual K) * (a₀.stem.hydroArg (localCoord (Rm a₀ n) z) + alp a₀ n z)) (centeredOut (dual K) g) := by
            refine Eq.trans hfld ?_
            rw [hst, hRm, halp]
            exact N42_1Fin.pullAdd_congr (fun z hz' => (eF hz').symm) (fun z _ => rfl) _
          show restrictField O _ = _
          rw [e3]
          exact N27_5FinHR.restrict_pull (subset_closure.trans hO2) C.fd C.bij.injOn (fun z hz => hV (C.bij.mapsTo hz)) (continuousOn_const.mul C.acont) _
      have hfpt : ∀ z ∈ H, f (pt z) = pt (localCoord f z) := fun z hz' => (toO_pt hz hg0 hz').1.trans (congrArg pt (toO_pt hz hg0 hz').2.symm)
      have hcd := N47_2Fin.Pie.cds_chart (θ := s.θ) hfpt C hws hV hen hch
      have h6 := b4.push (φ := f) (b5.st _).tame.sub continuousOn_id (mapsTo_id _) (toO_cont hz hg0) fun j => (hcd j).1.trans subset_closure
      refine Cvd.pre h6 fun j => ?_
      obtain ⟨p', hp'⟩ := (hcd j).2
      exact ⟨p', by rw [hp']; exact N63_1Fin.subarc_of_prefix ⟨1, ⟨zero_le_one, le_rfl⟩, N60_4Fin.part_all _⟩⟩)
    exact h5.mono fun g hg => hg trivial
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with g h hr i hi s
  have h1 := h i s hr
  rwa [show cpyN (low K w u g) i = i from min_eq_left hi] at h1

end IGBlueprint.Lib.N69_2Fin
