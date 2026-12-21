import IGBlueprint.Lib.N3_2ZhanRetargetAxis
import InteractingSLE.Spec.Zhan.TargetChangeProcessBrownianGood

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Zhan.Retarget

/-- The two actual retargeted scalar gaps in the original clock. The old
target is at β, and the retained force gap is the Möbius cross-ratio
multiple of the original first gap. -/
theorem axis_clock_gaps {d : ℝ} (hd : 0<d)
    {w : ℝ≥0  →  ℝ} {v : Fin 2  →  ℝ≥0  →  ℝ} {vL : Fin 0  →  ℝ≥0  →  ℝ}
    {T : ℝ≥0∞} (hsep : SepUpTo w (v 1) T)
    {t : ℝ≥0} (ht : (t:ℝ≥0∞)<T) :
    let u := (clk (rate d w (v 1)) t).toNNReal
    let xR : Fin (1+1+0)  →  ℝ := ![0,d]
    let H := newW (j:=1) (m:=0) xR w v u-newVL (j:=1) (m:=0) xR w vL v 0 u
    let K := newVR (j:=1) (m:=0) xR w v 0 u-newW (j:=1) (m:=0) xR w v u
    H=alpha d w (v 1) t/(v 1 t-w t) ∧
      (v 0 t<v 1 t  →  K=H*(v 0 t-w t)/(v 1 t-v 0 t)) := by
  intro u xR H K
  have hR := (hsep.isSep_of_lt ht).isRate hd
  have hmem : (t:ℝ)∈Icc (0:ℝ) t := ⟨t.2,le_rfl⟩
  have hpos := (hsep.isSep_of_lt ht).pos t hmem
  have hW : newW (j:=1) (m:=0) xR w v u=mob d w (v 1) t (w t) := by
    unfold newW
    change newPath d w (v 1) (mobPath d w (v 1) w) u=_
    rw [newPath_clk hR _ hmem]
    simp [mobPath]
  have hL : newVL (j:=1) (m:=0) xR w vL v 0 u=beta d w (v 1) t := by
    rw [show (0:Fin 1)=Fin.natAdd 0 (0:Fin 1) from rfl,newVL_natAdd_zero]
    change newPath d w (v 1) (beta d w (v 1)) u=_
    rw [newPath_clk hR _ hmem]
  have hV : newVR (j:=1) (m:=0) xR w v 0 u=mob d w (v 1) t (v 0 t) := by
    unfold newVR
    change newPath d w (v 1) (mobPath d w (v 1) (v 0)) u=_
    rw [newPath_clk hR _ hmem]
    simp [mobPath]
  have hY : 0<v 1 t-w t := by simpa [gap] using hpos
  have hH : H=alpha d w (v 1) t/(v 1 t-w t) := by
    dsimp [H]
    rw [hW,hL]
    simp [mob]
  refine ⟨hH,fun hD=>?_⟩
  dsimp [K]
  rw [hV,hW,hH]
  simp only [mob,Real.toNNReal_coe]
  field_simp [hY.ne',sub_ne_zero.mpr hD.ne']
  ring

/-- Compact full-time gaps of the global axis continuation yield the
actual old-target compact bounds throughout any finite retargeted horizon. -/
theorem axis_compact_old_target {S : ℝ≥0} {w l : ℝ≥0  →  ℝ}
    (hw : Continuous w) (hl : Continuous l) (h0 : l 0<w 0)
    (hpos : ∀ t : ℝ≥0,0<t  →  l t<w t) :
    ∃ m M : ℝ,0<m ∧ 0<M ∧ ∀ t∈Icc (0:ℝ≥0) S,m≤w t-l t ∧ w t-l t≤M := by
  have hnon : (Icc (0:ℝ≥0) S).Nonempty := ⟨0,le_rfl,zero_le⟩
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn hnon (hw.sub hl).continuousOn
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn hnon (hw.sub hl).continuousOn
  have hp (t : ℝ≥0) : 0<w t-l t := by
    rcases eq_zero_or_pos t with h|h
    · rw [h]; exact sub_pos.mpr h0
    · exact sub_pos.mpr (hpos t h)
  exact ⟨w a-l a,w b-l b,hp a,hp b,fun t ht=>⟨hmin ht,hmax ht⟩⟩

/-- The actual retained mark cannot meet the original target at a time
when both transformed gaps remain bounded. Positive lower bounds on
both transformed gaps give positive lower bounds on the original first
and intermark gaps. -/
theorem original_axis_gaps_lower {X D H K m M n N l : ℝ}
    (hX : 0≤X) (hD : 0<D) (hm : 0<m) (hn : 0<n)
    (hH : m≤H) (hHM : H≤M) (hK : n≤K) (hKN : K≤N)
    (hl : l≤X+D) (he : K=H*X/D) :
    l*n/(M+N)≤X ∧ l*m/(M+N)≤D := by
  have hHp : 0<H := hm.trans_le hH
  have hKp : 0<K := hn.trans_le hK
  have hS : 0<H+K := by positivity
  have hSN : 0<M+N := by linarith
  have hKD : K*D=H*X := (eq_div_iff hD.ne').1 he
  have hx : X=(X+D)*K/(H+K) := by
    apply (eq_div_iff hS.ne').2
    nlinarith
  have hd : D=(X+D)*H/(H+K) := by
    apply (eq_div_iff hS.ne').2
    nlinarith
  have hsum : 0≤X+D := add_nonneg hX hD.le
  have hsle : H+K≤M+N := add_le_add hHM hKN
  constructor
  · rw [hx]
    calc l*n/(M+N)≤((X+D)*K)/(M+N) :=
      div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hl hn.le).trans
        (mul_le_mul_of_nonneg_left hK hsum)) hSN.le
    _≤((X+D)*K)/(H+K) :=
      div_le_div_of_nonneg_left (mul_nonneg hsum hKp.le) hS hsle
  · rw [hd]
    calc l*m/(M+N)≤((X+D)*H)/(M+N) :=
      div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hl hm.le).trans
        (mul_le_mul_of_nonneg_left hH hsum)) hSN.le
    _≤((X+D)*H)/(H+K) :=
      div_le_div_of_nonneg_left (mul_nonneg hsum hHp.le) hS hsle

end IGBlueprint.Lib.N3_2
