import IGBlueprint.Lib.N4_3Sides
import IGBlueprint.Lib.N4_3Physical
import IGBlueprint.Lib.N4_3Heights
import IGBlueprint.Lib.N15_1GrowAe

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_3

theorem no_nearer {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ordered)
    {s : Side} {x : ℝ} (hs : x ∈ s.ray) (hno : ¬ ∃ y ∈ w.sites s, |y| < |x|)
    {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, (X ω).path ∈ landing x → w.cum s |x| ≤ k/2 - 4 := by
  by_cases h : w.cum s |x| ≤ k/2 - 4
  · exact ae_of_all _ fun _ _ => h
  have hn := N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hk.1 hw hs hno (not_le.1 h) hR
  have hx : x ≠ 0 := by
    intro he
    subst x
    simp [Side.ray] at hs
  filter_upwards [hn,hR.2.2] with ω ha hg hl
  obtain ⟨t,_,ht,-,-,-,he⟩ := physical_excursion hg.2 hx hl
  exact (ha t ht he).elim

theorem right_run {k x : ℝ} {w : Word} (hk : ordinary k) (hw : w.ordered) (hx : 0 < x)
    {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, (X ω).path ∈ landing x →
      (∑ i ∈ univ.filter (fun i => w.xR i ≤ x), w.ρR i) ≤ k / 2 - 4 ∧
      k / 2 - 2 ≤ ∑ i ∈ univ.filter (fun i => w.xR i < x), w.ρR i := by
  by_cases hex : ∃ i, w.xR i < x
  · obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
    haveI := hP
    have hη : ∀ᵐ ω ∂e.law, InteractingSLE.IsGeneratingTrace
        (fun t => (X ω).W t) (X ω).life (X ω).η := hae.mono fun _ h => h.2.1
    have h := right_constraints (η := fun ω => (X ω).η) hk.1 hk.2 hw hE hη hx hex
    filter_upwards [h,hae] with ω hω hg hl
    obtain ⟨t,p,ht,hp,hpt,hH,he⟩ := physical_excursion hg.2 hx.ne' hl
    exact hω t p ht hp hpt hH he
  · have hno : ¬ ∃ y ∈ w.sites .right, |y| < |x| := by
      rintro ⟨y,⟨b,hb⟩,hy⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.1 (show (y,b) ∈ w.right from hb)
      have hiy : w.xR i = y := by
        show (w.right.get i).1 = y
        rw [hi]
      rw [← hiy, abs_of_nonneg (hw.2.2.2 i), abs_of_pos hx] at hy
      exact hex ⟨i,by linarith⟩
    have hs : x ∈ Side.ray .right := by simpa [Side.ray,Side.sign] using hx
    have hcum : w.cum .right |x| = ∑ i ∈ univ.filter (fun i => w.xR i ≤ x), w.ρR i := by
      rw [Finset.sum_filter]
      change (∑ i : Fin w.right.length, if |w.xR i| ≤ |x| then w.ρR i else 0) = _
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonneg (hw.2.2.2 i), abs_of_pos hx]
      <;> constructor <;> intro h <;> linarith
    have hem : univ.filter (fun i => w.xR i < x) = ∅ := by
      exact Finset.filter_eq_empty_iff.2 fun i _ hi => hex ⟨i,hi⟩
    filter_upwards [no_nearer hk hw hs hno hR] with ω h hl
    rw [← hcum,hem,Finset.sum_empty]
    exact ⟨h hl,by linarith [hk.2]⟩

theorem left_run {k x : ℝ} {w : Word} (hk : ordinary k) (hw : w.ordered) (hx : x < 0)
    {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, (X ω).path ∈ landing x →
      (∑ i ∈ univ.filter (fun i => x ≤ w.xL i), w.ρL i) ≤ k / 2 - 4 ∧
      k / 2 - 2 ≤ ∑ i ∈ univ.filter (fun i => x < w.xL i), w.ρL i := by
  by_cases hex : ∃ i, x < w.xL i
  · obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
    haveI := hP
    have hη : ∀ᵐ ω ∂e.law, InteractingSLE.IsGeneratingTrace
        (fun t => (X ω).W t) (X ω).life (X ω).η := hae.mono fun _ h => h.2.1
    have h := left_constraints (η := fun ω => (X ω).η) hk.1 hk.2 hw hE hη hx hex
    filter_upwards [h,hae] with ω hω hg hl
    obtain ⟨t,p,ht,hp,hpt,hH,he⟩ := physical_excursion hg.2 hx.ne hl
    exact hω t p ht hp hpt hH he
  · have hno : ¬ ∃ y ∈ w.sites .left, |y| < |x| := by
      rintro ⟨y,⟨b,hb⟩,hy⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.1 (show (y,b) ∈ w.left from hb)
      have hiy : w.xL i = y := by
        show (w.left.get i).1 = y
        rw [hi]
      rw [← hiy, abs_of_nonpos (hw.2.1 i), abs_of_neg hx] at hy
      exact hex ⟨i,by linarith⟩
    have hs : x ∈ Side.ray .left := by simpa [Side.ray,Side.sign] using hx
    have hcum : w.cum .left |x| = ∑ i ∈ univ.filter (fun i => x ≤ w.xL i), w.ρL i := by
      rw [Finset.sum_filter]
      change (∑ i : Fin w.left.length, if |w.xL i| ≤ |x| then w.ρL i else 0) = _
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonpos (hw.2.1 i), abs_of_neg hx]
      <;> constructor <;> intro h <;> linarith
    have hem : univ.filter (fun i => x < w.xL i) = ∅ := by
      exact Finset.filter_eq_empty_iff.2 fun i _ hi => hex ⟨i,hi⟩
    filter_upwards [no_nearer hk hw hs hno hR] with ω h hl
    rw [← hcum,hem,Finset.sum_empty]
    exact ⟨h hl,by linarith [hk.2]⟩

theorem land_imp {k x : ℝ} {w : Word} (hk : ordinary k) (hw : w.ordered) {P : Prop}
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      ∀ᵐ ω ∂e.law, (X ω).path ∈ landing x → P) :
    ∀ᵐ c ∂chordal k w, Fresh c x → P := by
  by_cases hp : P
  · exact ae_of_all _ fun _ _ => hp
  have hn : ∀ᵐ c ∂chordal k w, c ∉ landing x := by
    refine N15_1.ae_chordal_of_runs hk.1 hw (measurable_landing x).compl ?_
    exact fun e X hR => (h e X hR).mono fun _ ha hl => hp (ha hl)
  exact hn.mono fun _ ha hf => (ha (fresh_mem_landing hf)).elim

theorem terminal {k x : ℝ} {w : Word} (hk : ordinary k) (hw : w.ordered) (hx : x ≠ 0) :
    ∀ᵐ c ∂chordal k w, Fresh c x →
      avoid k ≤ -(limUnder (𝓝[>] x) (w.heights k) + if 0 < x then period k else 0) / lam k - 1 ∧
      avoid k ≤ (limUnder (𝓝[<] x) (w.heights k) - if x < 0 then period k else 0) / lam k - 1 := by
  apply land_imp hk hw
  intro e X hR
  rcases lt_or_gt_of_ne hx with h|h
  · exact (left_run hk hw h hR).mono fun _ ha hl => negative_readings w hk.1 h (ha hl)
  · exact (right_run hk hw h hR).mono fun _ ha hl => positive_readings w hk.1 h (ha hl)

end IGBlueprint.Lib.N4_3
