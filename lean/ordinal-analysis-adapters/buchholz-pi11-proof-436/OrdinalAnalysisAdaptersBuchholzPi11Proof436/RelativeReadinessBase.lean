import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeReadySupport
import ParameterFreeReadersCoding.RelativePathExistence
import ParameterFreeReadersCoding.RelativePathAgreement
import ParameterFreeReadersCoding.RelativeBranchAgreement
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
namespace ParameterFreeReaders.Buchholz.ID
attribute [local simp] minRelBadAtX minRelBadAtY minRelBadNegAtX minRelBadNegAtY
theorem shiftT2Succ (x : NTerm) : ND.shiftT2 x.succ=(ND.shiftT2 x).succ := by simp [ND.shiftT2,relativeRenameSucc]
theorem shiftT3Succ (x : NTerm) : ND.shiftT3 x.succ=(ND.shiftT3 x).succ := by simp [ND.shiftT3,shiftT2Succ,relativeRenameSucc]
attribute [local simp] ND.nodeChecksAt ND.nodeCheckBodyAt ND.edgeChecksAtJ ND.edgeChecksAtX ND.edgeChecksAtY
attribute [local simp] ND.nodeChecksSubst ND.edgeChecksSubst ND.pathRecordSubst ND.pathRecordRename
attribute [local simp] ND.agreementAtX ND.agreementAtY ND.pathsAgreeSubst ND.pathsAgreeRename ND.pathAgreementSubst ND.pathAgreementRename
derive_ready_relative ND.nodeCheckElim
derive_ready_relative ND.edgeCheckElim
derive_ready_relative ND.rowNegEq
derive_ready_relative ND.rowNegEqRev
derive_ready_relative ND.minRelTransportY
derive_ready_relative ND.minRelTransportX
end ParameterFreeReaders.Buchholz.ID
