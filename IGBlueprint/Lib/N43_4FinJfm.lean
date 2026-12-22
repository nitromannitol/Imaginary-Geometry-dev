import IGBlueprint.Lib.N43_4FinPrF
import IGBlueprint.Lib.N43_4FinJgm
import IGBlueprint.Lib.N43_4FinJct
import IGBlueprint.Lib.N43_2FinTal
import IGBlueprint.Lib.N31_2Fin

/-!
# Node 43.4: a ray and the first part of a chord

`fibre_miss`: let the first part of a chord, up to a time `T`, be fixed, and let its real contacts be a null set. A ray from a point off
the hull which does not meet the first part does not end at a contact: in the chart of the cut it would end at a point where the
jump of the heights is above `-2`, or in a null set without marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open InteractingSLE (IsIntegratedSLEPath)
open QuantumZipper (fwdHull)
open IGBlueprint.Lib.N43_3Fin (ae_test)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6 path_of_fine lands_iff mem_late neBot_late law_stepsOf)

/-- The steps of a word, lowered for the angle `φ`. -/
def lw (k φ : ℝ) (v : Word) : Steps := (N7_1H.stepsOf k v).withHeight (-(φ * chi k))

theorem lw_valid (k φ : ℝ) (v : Word) : (lw k φ v).valid := N43_3Fin.valid_height (N7_1H.stepsOf_valid k v) _

/-- The law of the lowered field. -/
theorem lw_law {k φ : ℝ} (hk : flowing k) (v : Word) : (v.field k).map (fun g => shift g (-(φ * chi k))) = (lw k φ v).law := by
  have hm : ∀ c : ℝ, Measurable fun g : HField => shift g c := fun c => N14_1.measurable_shift_c c
  have hz : ∀ g : HField, shift g 0 = g := fun g => N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring
  have h1 := ExtMillerWu.law_shift hk (lw_valid k φ v) φ
  have h2 := ExtMillerWu.law_shift hk (N7_1H.stepsOf_valid k v) 0
  have h3 : (lw k φ v).word k 0 φ = (N7_1H.stepsOf k v).word k 0 0 := word_height (N7_1H.stepsOf_valid k v) k φ
  have h4 : (fun g : HField => shift g (0 * chi k)) = id := funext fun g => by rw [zero_mul]; exact hz g
  rw [h4, Measure.map_id, law_stepsOf] at h2
  rw [h3, ← h2] at h1
  rw [← h1, Measure.map_map (hm _) (hm _)]
  have e : (fun g : HField => shift g (-(φ * chi k))) ∘ (fun g => shift g (φ * chi k)) = id := funext fun g => by
    show shift (shift g _) _ = g
    rw [N25_2Pin.shift_shift, add_neg_cancel]; exact hz g
  rw [e, Measure.map_id]

variable {k θ φ : ℝ} {b b₀ : Steps} {v u : ℂ} {a b' : Stage} {T : ℝ≥0} {g h : HField}

/-- **The ray read in the chart of the cut**, for one field. -/
theorem cut_contra (R : Rst a b' T) (hv : v ∈ H \ fwdHull a.toDrive.realDriver T) (hv' : v ∉ a.η '' Icc 0 T) (o : One k θ b₀ v h)
    (hf : N28_2Fin.Fine (around hWin v) (halfRay k θ b₀ v h))
    (hn : ∀ n, (Ray.geometry hWin v (halfRay k θ b₀ v h) n).Prefix (halfPath k θ b₀ v h))
    (hu : u ∈ H) (hcov : (∀ t ∈ N43_2Fin.Lv k θ b₀ v h, pt (N43_2Fin.Xr k θ b₀ v h t) ∈ a.zipChart T '' half) →
      ∀ t ∈ N43_2Fin.Lv k θ b₀ v h, ∃ s : ℂ, (s = u ∨ ∃ r ∈ N43_2Fin.Lv k θ b u g, s = N43_2Fin.Xr k θ b u g r) ∧
        a.zipChart T (pt s) = pt (N43_2Fin.Xr k θ b₀ v h t))
    (o' : One k θ b u g) (hf' : N28_2Fin.Fine (around hWin u) (halfRay k θ b u g))
    (hno : ∀ x c : ℝ, realPt c ∈ (a.segment T).trace → a.zipChart T (realPt x) = realPt c → ¬ N43_2Fin.Lands k θ b u g (realPt x))
    (he : (halfPath k θ b₀ v h).finish ∈ (a.segment T).trace) : ¬ Disjoint (a.segment T).trace (halfPath k θ b₀ v h).openTrace := by
  intro hd
  rw [segment_trace R] at he hd
  have hoff : ∀ t ∈ N43_2Fin.Lv k θ b₀ v h, N43_2Fin.Xr k θ b₀ v h t ∈ H \ a.η '' Icc 0 T := fun t ht => by
    have h1 : N43_2Fin.Xr k θ b₀ v h t ∈ H := o.rep.path.maps ht
    refine ⟨h1, fun h2 => ?_⟩
    rcases o.split (mem_trace_live o hf ht hn) ⟨_, h1, rfl⟩ with h3 | h3
    · rw [OnePoint.coe_injective h3] at h2; exact hv' h2
    · exact Set.disjoint_left.1 hd ⟨_, h2, rfl⟩ h3
  have h1 : ∀ t ∈ N43_2Fin.Lv k θ b₀ v h, pt (N43_2Fin.Xr k θ b₀ v h t) ∈ a.zipChart T '' half := fun t ht => by
    rw [cut_half R]
    refine ⟨_, ?_, rfl⟩
    refine cut_conn R (trk_compact (trk_live hf ht)).2.isPreconnected ?_ (mem_insert _ _) hv (Or.inr ⟨t, self_mem_Iic, rfl⟩)
    refine insert_subset ⟨hv.1, hv'⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨n, hn'⟩ := ht
    exact hoff s ⟨n, le_trans hs hn'⟩
  have hP := o.rep.path
  have := neBot_late hP.ne hP.op
  have hm : MapsTo (a.zipChart T) half half := fun p hp => by
    have : a.zipChart T p ∈ a.zipChart T '' half := ⟨p, hp, rfl⟩
    rw [cut_half R] at this
    obtain ⟨y, hy, e⟩ := this
    rw [← e]; exact ⟨y, hy.1, rfl⟩
  have h2 := end_of_cover (f := a.zipChart T) (Y := fun t => pt (N43_2Fin.Xr k θ b₀ v h t)) (F := late (N43_2Fin.Lv k θ b₀ v h)) o'.rep.path hu
    (fun t ht => trk_live hf' ht) (fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩) o'.rep.end_mem o'.rep.lim R.unzip_spec.1 hm
    o.rep.lim o.finish ((mem_late hP.ne).2 (by
      obtain ⟨t₀, ht₀⟩ := hP.ne
      exact ⟨t₀, ht₀, fun t ht => hcov h1 t ht.1⟩))
  -- the end of the ray is a real contact
  have hreal : ∀ q ∈ frontier half, q = pole ∨ ∃ x : ℝ, q = realPt x := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact .inl rfl
    | coe y =>
      have hy0 : 0 ≤ y.im := N9_4Fin.mem_shut.1 (frontier_subset_closure hq)
      have hy : y.im = 0 := by
        by_contra hn
        rw [N17_2Far.isOpen_half.frontier_eq] at hq
        exact hq.2 ⟨y, lt_of_le_of_ne hy0 (Ne.symm hn), rfl⟩
      exact .inr ⟨y.re, congrArg pt (Complex.ext (by simp) (by simpa using hy))⟩
  have hc : (halfPath k θ b₀ v h).finish ≠ pole := by
    obtain ⟨y, -, e⟩ := he
    rw [← e]; exact OnePoint.coe_ne_infty _
  obtain ⟨c, hc'⟩ := (hreal _ o.rep.end_mem).resolve_left hc
  rcases hreal _ o'.rep.end_mem with e | ⟨x, e⟩
  · rw [e, cut_pole R] at h2; exact hc h2.symm
  · refine hno x c ?_ (by rw [← e, h2, hc']) (lands_iff.2 (e ▸ o'.rep.lim))
    rw [segment_trace R, ← hc']; exact he

/-- **The first part of a chord is fixed.** -/
theorem fibre_miss (R25 : R25.Repaired25_6) (hk : flowing k) (hk2 : k ≤ 2) {V : Word} (hV : V.ordered) {B : ℝ≥0 → ℝ} (R : Rst a b' T)
    (hp : IsIntegratedSLEPath k V.xL V.xR V.ρL V.ρR a.W (fun i => a.toDrive.left V i) (fun j => a.toDrive.right V j) B a.life)
    (h0 : volume {c : ℝ | realPt c ∈ (a.segment T).trace} = 0)
    (hv : v ∈ H \ fwdHull a.toDrive.realDriver T) (hv' : v ∉ a.η '' Icc 0 T) :
    ∀ᵐ g ∂(a.reword V T).field k, ∀ h : HField, g = pullAdd hWin (a.unzip T) (fun z => -chi k * -N37_3.logTerm a.toDrive.realDriver T z) h →
      One k θ b₀ v (shift h (-(φ * chi k))) → Phys k θ b₀ v (shift h (-(φ * chi k))) →
      (∀ n, (Ray.geometry hWin v (halfRay k θ b₀ v (shift h (-(φ * chi k)))) n).Prefix (halfPath k θ b₀ v (shift h (-(φ * chi k))))) →
      (halfPath k θ b₀ v (shift h (-(φ * chi k)))).finish ∈ (a.segment T).trace →
      ¬ Disjoint (a.segment T).trace (halfPath k θ b₀ v (shift h (-(φ * chi k)))).openTrace := by
  have hb := lw_valid k φ (a.reword V T)
  have hlift : Lift H (localCoord (a.zipChart T)) fun z => -N37_3.logTerm a.toDrive.realDriver T z :=
    lift_congr R.lift fun z hz => by show value (a.zipChart T (pt z)) = _; rw [R.unzip_spec.2 z hz]; rfl
  have hsub : a.zipChart T '' half ⊆ half := by
    rw [cut_half R]; exact image_mono sdiff_subset
  obtain ⟨u, hu, -, d1⟩ := chart_covers (θ := θ) (b₀ := b₀) (v := v) hk hb (cut_uni R) hsub hlift (by rw [cut_half R]; exact ⟨v, hv, rfl⟩)
  have d3 := ae_one (θ := θ) hk hk2 hb hu
  have d4 := N43_2Fin.ae_fine_half (θ := θ) hk hb hu
  -- the contacts and their preimages
  set C : Set ℝ := {c : ℝ | realPt c ∈ (a.segment T).trace} with hC
  have hCc : IsClosed C := by
    have h1 : IsClosed (a.segment T).trace := (N37_3.isCompact_trace _).isClosed
    exact h1.preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  set A : Set ℝ := {x : ℝ | ∃ c ∈ C, a.zipChart T (realPt x) = realPt c} with hA
  have hA0 : volume A = 0 := cut_null R hCc h0
  have d5 := N43_2Fin.nullStep N31_2Fin.n31_2 k θ _ u hk hb hu (A \ ((lw k φ (a.reword V T)).changes : Set ℝ)) disjoint_sdiff_left
    (measure_mono_null sdiff_subset hA0)
  have d6 : ∀ᵐ g ∂(lw k φ (a.reword V T)).law, ∀ x : ((lw k φ (a.reword V T)).changes : Set ℝ), (x : ℝ) ∈ A →
      ¬ N43_2Fin.Lands k θ (lw k φ (a.reword V T)) u g (realPt x) := by
    refine ae_all_iff.2 fun x => ?_
    by_cases hx : (x : ℝ) ∈ A
    swap
    · exact ae_of_all _ fun _ h => absurd h hx
    obtain ⟨c, hc, e⟩ := hx
    have hc' : realPt c ∈ (a.segment T).trace := hc
    rw [segment_trace R] at hc'
    obtain ⟨_, ⟨r, hr, rfl⟩, e1⟩ := hc'
    have h1 := jump_cut hk.1 hV R.ga hp R.inj R.lt hr.2 (OnePoint.coe_injective e1) (cut_lim R e) (-(φ * chi k) + θ * chi k)
    filter_upwards [ae_test (θ := θ) R25 hk hb hu x] with g h2 _ h3
    have h4 := (h2 h3).1
    have h5 : ((lw k φ (a.reword V T)).withHeight (θ * chi k)).value =
        fun y => (a.reword V T).heights k y + (-(φ * chi k) + θ * chi k) := funext fun y => by
      show (a.reword V T).heights k y + _ + _ = _; ring
    rw [h5] at h4
    exact absurd h4 (not_le.2 h1)
  have d7 := d1.and (d3.and (d4.and (d5.and d6)))
  rw [← lw_law hk] at d7
  filter_upwards [ae_of_ae_map (N14_1.measurable_shift_c _).aemeasurable d7] with g ⟨g1, g3, g4, g5, g6⟩ h hg x1 x2 x3 x4
  refine cut_contra R hv hv' x1 x2.1 x3 hu (fun hin => g1 _ ?_ x2 hin) g3 g4 (fun x c hc e hL => ?_) x4
  · have h1 := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) R.unzip_diff R.unzip_inj (fun z hz => by
        have : a.unzip T z ∈ a.unzip T '' H := ⟨z, hz, rfl⟩
        rw [R.unzip_image] at this; exact this.1)
      (continuousOn_const.mul R.lift.1 : ContinuousOn (fun z => -chi k * -N37_3.logTerm a.toDrive.realDriver T z) H)
      (g := fun z => -chi k * -N37_3.logTerm a.toDrive.realDriver T z) (g' := fun z => -chi k * -N37_3.logTerm a.toDrive.realDriver T z) (-(φ * chi k)) 0 (fun v _ => (sub_zero _).symm) h
    show _ = pullAdd hWin (localCoord (a.zipChart T)) (fun z => -chi k * -N37_3.logTerm a.toDrive.realDriver T z) _
    have h2 : EqOn (localCoord (a.zipChart T)) (a.unzip T) (points hWin) := fun z hz => by
      show value (a.zipChart T (pt z)) = _; rw [R.unzip_spec.2 z hz]; rfl
    refine Eq.trans ?_ (N14_1.pullAdd_congrOn (U := hWin) (V := hWin) h2 (fun _ _ => rfl) _).symm
    refine Eq.trans ?_ h1.symm
    rw [← hg, sub_zero]
  · by_cases hx : x ∈ ((lw k φ (a.reword V T)).changes : Set ℝ)
    · exact g6 ⟨x, hx⟩ ⟨c, hc, e⟩ hL
    · exact g5 x ⟨⟨c, hc, e⟩, hx⟩ hL

end IGBlueprint.Lib.N43_4Fin
