import MaskDefs
namespace Cert23
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
def ext18513 (x : B) : Bool := (x.cpop == 6) && ((x &&& 18513).cpop ≤ 2) && ((x &&& 37026).cpop ≤ 2) && ((x &&& 74052).cpop ≤ 2) && ((x &&& 148104).cpop ≤ 2) && ((x &&& 296208).cpop ≤ 2) && ((x &&& 331785).cpop ≤ 2) && ((x &&& 525445).cpop ≤ 2) && ((x &&& 592416).cpop ≤ 2) && ((x &&& 663570).cpop ≤ 2) && ((x &&& 1050890).cpop ≤ 2) && ((x &&& 1090049).cpop ≤ 2) && ((x &&& 1184832).cpop ≤ 2) && ((x &&& 1327140).cpop ≤ 2) && ((x &&& 2101780).cpop ≤ 2) && ((x &&& 2180098).cpop ≤ 2) && ((x &&& 2228513).cpop ≤ 2) && ((x &&& 2369664).cpop ≤ 2) && ((x &&& 2654280).cpop ≤ 2) && ((x &&& 4203560).cpop ≤ 2) && ((x &&& 4360196).cpop ≤ 2) && ((x &&& 4457026).cpop ≤ 2) && ((x &&& 4739328).cpop ≤ 2) && ((x &&& 5308560).cpop ≤ 2)
end Cert23
